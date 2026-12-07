-- Prove2me | Theorems.hex_98.hex_e6.Thm_CityQOTP_pqc_entropy_lower_bound
-- name    : CityQOTP.pqc_entropy_lower_bound
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:33:44.101059+00:00
-- url     : https://prove2.me/theorems/98e60aee-1db9-525c-8a57-febeb129fd56
-- title:
--   Encrypting $n$ qubits needs $2n$ bits of key entropy
-- statement:
--   A channel $P=(K,p,U)$ on a finite register $A$ consists of a finite key set $K$, weights $p_k$ and operators $U_k$ on $\mathbb{C}^A$; it is *valid* if $p$ is a probability distribution and every $U_k$ is unitary. It encrypts by $\mathcal{E}_P(M)=\sum_k p_kU_kMU_k^\dagger$ (and $\mathcal{E}^R_P$ acts as $U_k\otimes 1$ on $A\otimes R$), and is *perfectly private with output* $\rho_0$ if $\mathcal{E}_P(\rho)=\rho_0$ for every density matrix $\rho$ on $A$.
--
--   (AMTW00, Theorem 5.1; BR00, Theorem 6.3; the per-key bound is the key step of both proofs.) Let $P=(K,p,U)$ be a valid channel on a finite register $A$ that is perfectly private with some output $\rho_0$. Then $p_k\,|A|^2\le 1$ for every $k\in K$, and
--
--   $$\sum_{k\in K}-p_k\ln p_k\;\ge\;2\ln|A| ,$$
--
--   with the conventions $0\ln 0=0$ and, for $A=\emptyset$, $\ln 0=0$. For $A=\{0,1\}^n$ this is $H(p)\ge 2n$ bits.
-- source:
--   Ambainis–Mosca–Tapp–de Wolf, Private quantum channels, FOCS 2000, https://arxiv.org/abs/quant-ph/0003101, Theorem 5.1; Boykin–Roychowdhury, Optimal encryption of quantum bits, https://arxiv.org/abs/quant-ph/0003059, Theorem 6.3

import Mathlib
import Definitions.hex_fa.hex_16.Def_CityQOTP

namespace CityQOTP

open scoped BigOperators Matrix ComplexOrder

/-- **Entropy lower bound for private quantum channels** (AMTW00 Theorem 5.1; BR00
Theorem 6.3; the per-key bound is the key step of both proofs). In a perfectly private quantum channel on a register `A`, every key has
probability at most `1 / |A|²`; consequently the Shannon entropy of the key (in nats) is at
least `2 log |A|`. For `A` = `n` qubits this is `H(p) ≥ 2n` bits. -/
theorem pqc_entropy_lower_bound {A : Type} [Fintype A] [DecidableEq A] (P : PQC A)
    (hP : P.IsValid) (ρ₀ : Matrix A A ℂ) (hpriv : P.IsPrivate ρ₀) :
    (∀ k, P.p k * (Fintype.card A : ℝ) ^ 2 ≤ 1) ∧
      2 * Real.log (Fintype.card A) ≤ ∑ k, Real.negMulLog (P.p k) := by
  sorry

end CityQOTP
