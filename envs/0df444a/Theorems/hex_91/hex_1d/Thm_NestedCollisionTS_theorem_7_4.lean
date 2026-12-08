-- Prove2me | Theorems.hex_91.hex_1d.Thm_NestedCollisionTS_theorem_7_4
-- name    : NestedCollisionTS.theorem_7_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:10:33.082332+00:00
-- url     : https://prove2.me/theorems/911d2787-34d2-554f-85c6-ea96e7c57fb9
-- title:
--   Theorem 7.4 — compressed database: K same-sum ℓ-tuples at some point has probability O(T²(T+k₀)^{ℓ−1}/(K_sol²N))^{K_sol} (corrected: i = 1..ℓ and the display's bound)
-- statement:
--   **Theorem 7.4** (arXiv:2602.23763v3, pp. 30-31). Let $\ell>0$ and $k_0,\dots,k_\ell\ge0$. Assume the database of $|\psi_{st}\rangle$ has at most $k_0$ non-$\perp$ entries, and at most $k_i$ $i$-tuples with any common sum for $i=1,\dots,\ell$. Let $M$ be sufficiently large and $K>\max_i k_i$, and let $K_{sol}$ be the non-negative root of $f(x)=x^\ell+\sum_{i=0}^{\ell-1}k_{\ell-i}x^i-K$. If $K_{sol}=\Omega(\log N)$, then for every quantum algorithm with $T=\Omega(K)$ $\mathsf{CPhO}$ queries followed by $T$ $\mathsf{StdDecomp}$, the following probability is at most $O\big(T^2(T+k_0)^{\ell-1}/(K_{sol}^2N)\big)^{K_{sol}}$: the probability that at some point the database holds $K$ distinct $\ell$-tuples with the same sum. This probability is $\|E|\psi_{st}\rangle\|^2$ for the first-hit operator $E$ of the display (`firstHitOp`).
--
--   Lean: $N=2^n$. $c_K,c_T>0$ are fixed first, then $C$, $a$ and $N_*$, with $M\ge N^a$. The query register has a $\perp$ symbol (p. 30), $|\psi_{st}\rangle$ is a unit vector, and the $U_j$ are unitaries on $XUWR$.
--
--   Differences from the source:
--   - correction: "for i = 1, 2, ⋯, ℓ−1, Π^{i,*}_{>k_i}|ψ_st⟩ = 0" (the "in other words" line) → Π^{i,*}_{>k_i}|ψ_st⟩ = 0 for i = 1, …, ℓ; reason: the bullet says "For i = 1, 2, ⋯, ℓ" and f uses k_ℓ (k_ℓ − K ≤ 0 at x = 0); the induction (p. 31, (10)-(11)) starts from the bound k_ℓ on the ℓ-tuples
--   - correction: the display "= O(T^{ℓ+1}/(K_sol² N))^{K_sol}" → ≤ (C T²(T + k₀)^{ℓ-1}/(K_sol² 2^n))^{K_sol}, the bound of the words; reason: the sentence before the display and the proof's last line (p. 38) give T²(T+k₀)^{ℓ-1}; the two agree when k₀ = O(T) (BRIEF pitfall)
--   - encoding: "M sufficiently large", "K_sol = Ω(log N)", "T = Ω(K)" and the O → ∀ c_K c_T, ∃ C a N_*: M ≥ N^a, K_sol ≥ c_K log N, T ≥ c_T K; the constant inside the power; reason: standing asymptotic convention of the plan (BRIEF standing assumption 1)
--   - encoding: "K_sol the only real non-negative root of f" → any real K_sol ≥ 0 with f(K_sol) = 0; reason: the root is unique (p. 31), so this is the same number
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Theorem 7.4, p. 30

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Theorem 7.4** (arXiv:2602.23763v3, pp. 30-31; corrected index range). Let `ℓ > 0` and
`k₀, k₁, …, k_ℓ ≥ 0` be integers with: the number of non-`⊥` entries of the database is at most
`k₀` (`Π_{>k₀}|ψ_st⟩ = 0`) and, for `i = 1, …, ℓ`, the number of `i`-tuples with the same sum is at
most `k_i` (`Π^{i,*}_{>k_i}|ψ_st⟩ = 0`). Let `M` be sufficiently large and `K > max_i k_i`, and let
`K_sol` be the non-negative root of `f(x) = x^ℓ + ∑_{i=0}^{ℓ-1} k_{ℓ-i} x^i − K`. If
`K_sol = Ω(log N)`, then for any quantum algorithm with `T = Ω(K)` compressed phase oracle queries
and `T` additional `StdDecomp` after that, the probability that at some point there are `K`
distinct `ℓ`-tuples with the same sum in the database is at most
`O(T²(T + k₀)^{ℓ-1} / (K_sol² N))^{K_sol}`; that is, `‖E|ψ_st⟩‖²` is at most this, for the
first-hit operator `E` of the display (`firstHitOp`).

Reading: `N = 2^n`; `c_K, c_T > 0` fixed first, then `C`, `a`, `N_*`; `M ≥ N^a`. The paper's "in
other words" line ranges over `i = 1, …, ℓ-1` while the bullet and `f` use `k_ℓ`: `i = 1, …, ℓ` is
used. The display's right-hand side `O(T^{ℓ+1} / (K_sol² N))^{K_sol}` is replaced by the bound of the
words and of the proof's last line (p. 38), `O(T²(T + k₀)^{ℓ-1} / (K_sol² N))^{K_sol}` (they agree
when `k₀ = O(T)`). `K_sol` is any non-negative root of `f` (it is unique). The state `|ψ_st⟩` is a
unit vector; the query register has a symbol `⊥` (p. 30); the unitaries `U_j` act on `XUWR`. -/
theorem theorem_7_4 (l : ℕ) (hl : 1 ≤ l) (cK cT : ℝ) (hcK : 0 < cK) (hcT : 0 < cT) :
    ∃ C : ℝ, 0 < C ∧ ∃ a : ℝ, ∃ Nstar : ℕ, ∀ (n M : ℕ) (W R : Type) [Fintype W] [DecidableEq W]
      [Fintype R] [DecidableEq R], Nstar ≤ 2 ^ n → ((2 : ℝ) ^ n) ^ a ≤ M →
      ∀ (kk : ℕ → ℕ) (K T : ℕ) (Ksol : ℝ), (∀ i ∈ Finset.Icc 1 l, kk i < K) →
        0 ≤ Ksol → fSol l K kk Ksol = 0 → cK * Real.log ((2 : ℝ) ^ n) ≤ Ksol →
        cT * K ≤ T →
      ∀ ψ : AReg (Option (Fin M)) W R n × CDB (Fin M) n → ℂ, IsUnitVec ψ →
        (dbProj (X := Option (Fin M)) (W := W) (R := R) (fun D => kk 0 < dbSize D)).mulVec ψ = 0 →
        (∀ i ∈ Finset.Icc 1 l,
          (dbProj (X := Option (Fin M)) (W := W) (R := R)
            (fun D => kk i < dbMaxSameSum i D)).mulVec ψ = 0) →
      ∀ U : ℕ → Matrix (AReg (Option (Fin M)) W R n) (AReg (Option (Fin M)) W R n) ℂ,
        (∀ j, U j ∈ Matrix.unitaryGroup (AReg (Option (Fin M)) W R n) ℂ) →
        ∑ z, Complex.normSq ((firstHitOp l K T U).mulVec ψ z) ≤
          (C * (T : ℝ) ^ 2 * ((T : ℝ) + kk 0) ^ (l - 1) / (Ksol ^ 2 * 2 ^ n)) ^ Ksol := by sorry

end NestedCollisionTS
