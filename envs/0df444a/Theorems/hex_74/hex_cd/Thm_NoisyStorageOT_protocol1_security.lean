-- Prove2me | Theorems.hex_74.hex_cd.Thm_NoisyStorageOT_protocol1_security
-- name    : NoisyStorageOT.protocol1_security
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:00.57736+00:00
-- url     : https://prove2.me/theorems/74cd2075-714c-5281-9c38-09c0f0c56001
-- title:
--   Sec. II.A: Protocol 1 is secure against individual-storage attacks, $\delta_{sec}\le2^{\ell/2-1}\Delta_{\max}^{(\log(4/3)/2)n}$, and arbitrarily secure for large $n$
-- statement:
--   **Bound.** Let $n\ge1$ and $\ell\ge0$, and let $\mathcal F$ be a two-universal class of functions $\{0,1\}^n\to\{0,1\}^\ell$. Let $S=\bigotimes_{i=1}^nS_i$ be any individual-storage attack: $S_i:\mathbb C^2\to\mathbb C^{d_i}$ are arbitrary quantum channels (Bob's partial measurement and storage noise). Let $C'$ be the choice bit of p. 4, $\bar C'$ the other basis, and $\Delta_{\max}=\max_i\Delta(S_i)$. In Protocol 1, $X$, $\Theta$, $F_+$ and $F_\times$ are independent and uniform, and $S_b=F_b(X|_{I_b})$. Then
--   $$\delta_{sec}=d(S_{\bar C'}|S_{C'}C'\rho_B)\le2^{\ell/2-1}\,(\Delta_{\max})^{\frac{\log(4/3)}2n}.$$
--   Here $\rho_B$ consists of $\Theta$ (equivalently $I_+,I_\times$), $F_+$, $F_\times$ and $\bigotimes_iS_i(\sigma_{X_i,\Theta_i})$, and $\log$ is base 2.
--
--   **Arbitrarily high security.** For every $\Delta_0<1$, every $\ell$ and every $\varepsilon>0$ there is $N$ such that $\delta_{sec}<\varepsilon$ for every $n\ge N$, every two-universal class $\mathcal F$ of functions $\{0,1\}^n\to\{0,1\}^\ell$, and every attack with $\Delta(S_i)\le\Delta_0$ for all $i$.
--
--   Differences from the source:
--   - reading: $\Delta$ is introduced only through the inequality (4) → $\Delta(S)=\sqrt{P_g(X|S(\sigma_+))P_g(X|S(\sigma_\times))}$, the tight value; reason: the paper's maximization of $\Delta$ (Theorem 2), Lemma 3 and the values on pp. 3, 5 and 7 are about the tight value
--   - encoding: super-operators $S_i:\mathbb C^2\to\mathbb C^{k}$ → Kraus-form channels `WildeQIT.QChannel (Fin 2) (Fin k)`; reason: Choi-Kraus theorem: the same set of maps
--   - encoding: Bob's register holds $I_+,I_\times$ and the bit $C'$ → Bob's register holds $\Theta$; the constant $C'$ is omitted; reason: $\Theta$ and $(I_+,I_\times)$ determine each other, and $C'$ is a fixed function of $S$, so conditioning on it changes nothing (Eq. (2))
--   - encoding: $n$ qubits, $\Delta_{\max}=\max_i\Delta(S_i)$ → $1\le n$; reason: $\max_i\Delta(S_i)$ over an empty index set is undefined; only $n=0$ is excluded
--   - reading: $\log(4/3)$ → $\log_2(4/3)$; reason: logarithms are base 2 throughout the paper (binary entropy, Lemma 4's proof needs $p^{-\lambda}+p^{1-\lambda}=2$ at $p=1/2$)
--   - reading: "this shows that for any collective attacks there exists an $n$ which yields arbitrarily high security" → for every $\Delta_0<1$, $\ell$ and $\varepsilon>0$ there is $N$ such that $\delta_{sec}<\varepsilon$ for all $n\ge N$, all two-universal $\mathcal F$ and all attacks with $\Delta(S_i)\le\Delta_0$; reason: the attack has one channel per qubit and changes with $n$, so 'any noisy superoperator has $\Delta<1$' (Lemma 3) is used through a uniform bound $\Delta_0<1$; the sentence follows from the bound since $\Delta_0^{(\log(4/3)/2)n}\to0$
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Sec. II.A, security bound for Protocol 1 (p. 4)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_2c.hex_c5.Def_NoisyStorageOT_CQ
import Definitions.hex_6d.hex_d1.Def_NoisyStorageOT_TwoUniversal
import Definitions.hex_40.hex_39.Def_NoisyStorageOT_BB84
import Definitions.hex_d4.hex_9f.Def_NoisyStorageOT_Protocol1

/-!
# NoisyStorageOT.protocol1_security

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3.

Sec. II.A (iii), security bound for Protocol 1 (p. 4) — main goal.

"Lemma 4 together with the bound `∏_i P_g(X_i|S_i(σ_{C̄′})) ≤ (Δ_max)^n` lets us conclude that
`δ_sec ≤ 2^{ℓ/2 − 1} · (Δ_max)^{(log(4/3)/2) n}`. Lemma 3 shows that for essentially any noisy
super-operator `Δ(S) < 1`. This shows that for any collective attacks there exists an `n` which
yields arbitrarily high security."

`log` is base 2. The second conjunct is the "arbitrarily high security" sentence: if every
`Δ(S_i) ≤ Δ_0 < 1`, then for every `ℓ` and `ε > 0` the security error is below `ε` for all large
`n`, uniformly over the two-universal class and the attack.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace NoisyStorageOT

theorem protocol1_security :
    (∀ (n ℓ : ℕ), 1 ≤ n → ∀ (𝓕 : Finset (Hash n ℓ)), IsTwoUniversal 𝓕 →
      ∀ (d : Fin n → ℕ) (S : (i : Fin n) → WildeQIT.QChannel (Fin 2) (Fin (d i))),
        deltaSec 𝓕 S ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 2 - 1) *
          DeltaMax S ^ (Real.logb 2 (4 / 3) / 2 * (n : ℝ))) ∧
    (∀ Δ₀ : ℝ, Δ₀ < 1 → ∀ ℓ : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (𝓕 : Finset (Hash n ℓ)), IsTwoUniversal 𝓕 →
      ∀ (d : Fin n → ℕ) (S : (i : Fin n) → WildeQIT.QChannel (Fin 2) (Fin (d i))),
        (∀ i, Delta (S i) ≤ Δ₀) → deltaSec 𝓕 S < ε) := by sorry

end NoisyStorageOT
