-- Prove2me | Theorems.hex_94.hex_3a.Thm_BertsekasShreve_BorelFinite_iterate_le_J
-- name    : BertsekasShreve.BorelFinite.iterate_le_J
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T08:18:48.868528+00:00
-- url     : https://prove2.me/theorems/943af23c-c5f9-4afd-b25a-be2ad7064818
-- title:
--   Every policy costs at least $T^K(J_0)$: $T^K(J_0)\le J_{K,\pi}$ (Eq. (20) of Chapter 8)
-- statement:
--   Let $(S,C,U,W,p,f,\alpha,g,N)$ be a finite horizon Borel model satisfying (F⁺) or (F⁻), let $J_0\equiv 0$, and let $T$ be the dynamic programming operator
--   $$
--   T(J)(x)=\inf_{u\in U(x)}\Big\{g(x,u)+\alpha\int_S J(x')\,t(dx'\mid x,u)\Big\}.
--   $$
--   Then for every policy $\pi\in\Pi'$ (history-dependent and randomized), every $K\le N$ and every $x\in S$,
--   $$
--   T^K(J_0)(x)\le J_{K,\pi}(x).
--   $$
--
--   This is inequality (20) in the proof of Proposition 8.2; taking the infimum over $\pi$ gives $T^K(J_0)\le J^*_K$, one half of the dynamic programming algorithm $J^*_K=T^K(J_0)$.
-- source:
--   D. P. Bertsekas and S. E. Shreve, Stochastic Optimal Control: The Discrete-Time Case (1978), Chapter 8, proof of Proposition 8.2, Eq. (20), p. 198

import Mathlib
import Definitions.hex_02.hex_1c.Def_BertsekasShreve_BorelFinite_Model
import Definitions.hex_4c.hex_ad.Def_BertsekasShreve_BorelFinite_Policy
import Definitions.hex_e6.hex_f5.Def_BertsekasShreve_BorelFinite_Operators

namespace BertsekasShreve.BorelFinite

/-- Eq. (20) of Chapter 8 (proof of Proposition 8.2, p. 198). Under (F⁺) or (F⁻), the `K`-stage
cost of every policy `π ∈ Π′` (history-dependent and randomized) dominates the `K`-th iterate of
the dynamic programming operator: `T^K(J₀)(x) ≤ J_{K,π}(x)`. -/
theorem iterate_le_J {S C W : Type*}
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [BertsekasShreve.AnalyticSelection.IsBorelSpace S] [Nonempty S]
    [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C] [BertsekasShreve.AnalyticSelection.IsBorelSpace C] [Nonempty C]
    [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W] [BertsekasShreve.AnalyticSelection.IsBorelSpace W] [Nonempty W]
    (M : Model S C W)
    (hF : FPlus M ∨ FMinus M) (π : Policy M) (K : ℕ) (hKN : K ≤ M.N) (x : S) :
    (T M)^[K] (J0 S) x ≤ J M K π x := by sorry

end BertsekasShreve.BorelFinite
