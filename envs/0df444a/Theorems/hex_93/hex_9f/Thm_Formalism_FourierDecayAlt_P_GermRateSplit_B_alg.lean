-- Prove2me | Theorems.hex_93.hex_9f.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_B_alg
-- name    : Formalism.FourierDecayAlt.P.GermRateSplit.B_alg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:26:15.357541+00:00
-- url     : https://prove2.me/theorems/939f2d36-00f4-51cf-9cdd-8bd64d4b70c3
-- title:
--   Germ Rate Split: B alg
-- statement:
--   The Germ Rate Split construction uses the B alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeightProductGermIndep.lean#L133-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeightProductGermIndep.lean#L133-L146

import Definitions.hex_36.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Lam1
import Definitions.hex_29.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeightProductGermIndep
import Theorems.hex_e6.hex_1d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L3_Lam1
import Theorems.hex_68.hex_a9.Thm_Formalism_FourierDecayAlt_P_Mx6_L3_Lam1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GermRateSplit
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]

theorem Formalism.FourierDecayAlt.P.GermRateSplit.B_alg (u R Gm dG βn qL nh bh sR κ π' : ℝ) (hu : 0 < u) (hR : 0 < R) (hGm : 0 < Gm) (hdG : 0 < dG)
    (hβ : 0 < βn) (hbh : 0 < bh) (hs : 0 < sR) (n j : ℕ) (hκ : κ * R * Gm = 1) (hπ : 0 < π')
    (hqL : 0 < qL) :
    (sR * u ^ n)⁻¹ * (√(R ^ (2 * n) / dG))⁻¹ *
        (√nh * ((R ^ n)⁻¹ * u) ^ ((n + 1) * ((j + 1) + n - 1)) / (bh * (βn * (κ ^ (n ^ 2))⁻¹ / π' ^ n))) * qL⁻¹ =
      (√nh / bh * (√dG * ((R ^ (n + 1))⁻¹) ^ (n * ((j + 1) + n)) * βn⁻¹ * (π'⁻¹ ^ n * qL)⁻¹ / (Gm ^ ((n + 1) * n ^ 2)))) *
        (u ^ (n + 1)) ^ j * (sR⁻¹ * (Gm ^ n * u) ^ (n ^ 2)) := by sorry
