-- Prove2me | Theorems.hex_d8.hex_d8.Thm_CongruencyTU_M03_Ellipsoid_det_step_contraction
-- name    : CongruencyTU.M03.Ellipsoid.det_step_contraction
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-14T02:35:51.253372+00:00
-- url     : https://prove2.me/theorems/d8d82214-cbf7-55a7-b292-ca194bdc5d6e
-- title:
--   Determinant contraction of one rounded central ellipsoid cut
-- statement:
--   For dimension d ≥ 2, a positive-definite symmetric shape matrix Q, normalized cut normal g with gᵀQg = 1, and rounding parameter η with 8d(d+1)η ≤ 1, any symmetric PSD matrix Q′ dominated by (1+η)⁴ cutShape(Q, g, 1/(d+1)) satisfies det(Q′) ≤ exp(−1/(2(d+1))) det(Q).
-- source:
--   Auxiliary result for the Lean formalization of Lemma 25 in Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3. The implementation and its verification are original to this formalization.

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_ab.hex_1d.Def_CongruencyTU_M03RowMath

open Matrix CongruencyTU CongruencyTU.M03 CongruencyTU.M03.Ellipsoid

theorem CongruencyTU.M03.Ellipsoid.det_step_contraction {d : ℕ} (hd : 2 ≤ d)
    {Q Q' : Matrix (Fin d) (Fin d) ℝ} {g : Fin d → ℝ} {μ η : ℝ}
    (hQ : Q.IsSymm) (hQ' : Q'.IsSymm) (hμ : 0 < μ) (hη : 0 ≤ η)
    (hη_small : 8 * (d : ℝ) * ((d : ℝ) + 1) * η ≤ 1)
    (hpos : ∀ a, μ * (a ⬝ᵥ a) ≤ a ⬝ᵥ (Q *ᵥ a))
    (hQ'psd : ∀ a, 0 ≤ a ⬝ᵥ (Q' *ᵥ a))
    (hg : g ⬝ᵥ (Q *ᵥ g) = 1)
    (hround : ∀ a, a ⬝ᵥ (Q' *ᵥ a) ≤
      (1 + η) ^ 4 * (a ⬝ᵥ (cutShape Q g (1 / ((d : ℝ) + 1)) *ᵥ a))) :
    Q'.det ≤ Real.exp (-(1 : ℝ) / (2 * ((d : ℝ) + 1))) * Q.det := by sorry
