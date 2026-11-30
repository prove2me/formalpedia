-- Prove2me | Theorems.hex_92.hex_7e.Thm_Formalism_MainNotions_LeviCoordinates_pj_fubini
-- name    : Formalism.MainNotions.LeviCoordinates.pj_fubini
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:29:58.564042+00:00
-- url     : https://prove2.me/theorems/927ede67-0b04-44d1-81ef-5a7818059fdf
-- title:
--   Levi Coordinates: pj fubini
-- statement:
--   The Levi Coordinates construction uses the pj fubini property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/PjStarProj.lean#L64-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/PjStarProj.lean#L64-L107

import Definitions.hex_65.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionConvolutionIdentity
import Definitions.hex_4a.hex_81.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjStarProj
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.PlaceDegreeData (phA IsOpIntA)
variable {G1 G2 : Type} [Group G1] [Group G2] [MeasurableSpace G1] [MeasurableSpace G2]
  (μ1 : Measure G1) (μ2 : Measure G2) [SFinite μ1] [SFinite μ2]
  {Hp : Type} [NormedAddCommGroup Hp] [InnerProductSpace ℂ Hp] [CompleteSpace Hp]

theorem Formalism.MainNotions.LeviCoordinates.pj_fubini (R : G1 × G2 → (Hp →L[ℂ] Hp)) (hmul : ∀ g h, R (g * h) = R g ∘L R h)
    (hU : ∀ g x, ‖R g x‖ = ‖x‖)
    (hmeas : ∀ x y : Hp, AEStronglyMeasurable (fun g => ⟪x, R g y⟫_ℂ) (μ1.prod μ2))
    (φ1 : G1 → ℂ) (φ2 : G2 → ℂ) (hφ : Integrable (fun p : G1 × G2 => φ1 p.1 * φ2 p.2) (μ1.prod μ2))
    (P1 P2 T : Hp →L[ℂ] Hp)
    (hP1 : ∀ x y : Hp, ⟪x, P1 y⟫_ℂ = ∫ g, φ1 g * ⟪x, R (g, 1) y⟫_ℂ ∂μ1)
    (hP2 : ∀ x y : Hp, ⟪x, P2 y⟫_ℂ = ∫ k, φ2 k * ⟪x, R (1, k) y⟫_ℂ ∂μ2)
    (hT : ∀ x y : Hp, ⟪x, T y⟫_ℂ = ∫ p, (φ1 p.1 * φ2 p.2) * ⟪x, R p y⟫_ℂ ∂(μ1.prod μ2)) :
    T = P1 ∘L P2 ∧ T = P2 ∘L P1 := by sorry
