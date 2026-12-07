-- Prove2me | Theorems.hex_6e.hex_46.Thm_CityMoE_overlap_lemma
-- name    : CityMoE.overlap_lemma
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:29:50.054127+00:00
-- url     : https://prove2.me/theorems/6e467ca9-f63e-5db4-9ca6-3af32a13c231
-- title:
--   Overlap lemma for projectors and orthogonal permutations
-- statement:
--   Let $I$, $K$ be finite sets, $\{P_i\}_{i\in I}$ projectors on a finite-dimensional Hilbert space, and $\{\pi_k\}_{k\in K}$ permutations of $I$ such that for every $i\in I$ the map $k\mapsto\pi_k(i)$ is a bijection $K\to I$. Let $c_k\ge 0$ satisfy $\|P_iP_{\pi_k(i)}\|\le c_k$ for all $i\in I$, $k\in K$, i.e.
--
--   $$\big(P_iP_{\pi_k(i)}\big)^\dagger\big(P_iP_{\pi_k(i)}\big)\le c_k^2\cdot 1 .$$
--
--   Then
--
--   $$\sum_{i\in I}P_i\;\le\;\Big(\sum_{k\in K}c_k\Big)\cdot 1 .$$
--
--   Equivalently, $\big\|\sum_iP_i\big\|\le\sum_k\max_i\|P_iP_{\pi_k(i)}\|$.
-- source:
--   Tomamichel–Fehr–Kaniewski–Wehner, A monogamy-of-entanglement game with applications to device-independent quantum cryptography, New J. Phys. 15 (2013), https://arxiv.org/abs/1210.4359, Lemma 2 (projector case)

import Mathlib
import Definitions.hex_13.hex_9f.Def_CityMoE

namespace CityMoE

open scoped BigOperators Matrix ComplexOrder

/-- **Overlap lemma** (Tomamichel–Fehr–Kaniewski–Wehner 2013, Lemma 2, for projectors). Let
`P i` (`i : I`) be orthogonal projectors and `π k` (`k : Kk`) permutations of `I` such that for
every `i` the map `k ↦ π k i` is a bijection `Kk → I` (mutually orthogonal permutations). If
`‖P i * P (π k i)‖ ≤ c k` for all `i`, i.e. `(P i * P (π k i))ᴴ * (P i * P (π k i)) ≤ (c k)² • 1`,
then `∑ i, P i ≤ (∑ k, c k) • 1`. -/
theorem overlap_lemma {ι I Kk : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [Fintype Kk]
    (P : I → Matrix ι ι ℂ) (hP : ∀ i, IsProjector (P i))
    (π : Kk → Equiv.Perm I) (hπ : ∀ i, Function.Bijective (fun k => π k i))
    (c : Kk → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hov : ∀ k i, (((c k ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
      (P i * P (π k i))ᴴ * (P i * P (π k i))).PosSemidef) :
    (((∑ k, c k : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - ∑ i, P i).PosSemidef := by
  sorry

end CityMoE
