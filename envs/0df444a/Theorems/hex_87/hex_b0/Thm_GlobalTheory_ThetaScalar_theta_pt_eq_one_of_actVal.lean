-- Prove2me | Theorems.hex_87.hex_b0.Thm_GlobalTheory_ThetaScalar_theta_pt_eq_one_of_actVal
-- name    : GlobalTheory.ThetaScalar.theta_pt_eq_one_of_actVal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T21:08:12.885026+00:00
-- url     : https://prove2.me/theorems/87b082c2-fedb-451a-aec3-6eee80ed07e4
-- title:
--   Theta Scalar: theta pt eq one of act Val
-- statement:
--   The Theta Scalar construction uses the theta pt eq one of act Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorsionEqOneOfTranslationKeepsRatios.lean#L399-L411
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorsionEqOneOfTranslationKeepsRatios.lean#L399-L411

import Mathlib
import Definitions.hex_bd.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SquareUnits
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaScalar
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
  ReciprocityTheory.ChartRestriction.G.H1.SectionArithmetic ReciprocityTheory.ChartRestriction.G.H1.SquareUnits
variable {F : Type} [Field F] [IsAlgClosed F]

theorem GlobalTheory.ThetaScalar.theta_pt_eq_one_of_actVal (hW : WeilSt) (hN : WeilNondegSt) (hH : GlobalSectionsRankAlgClosed)
    (P : PolAV (Spec (CommRingCat.of F))) (k : ℕ) (hk : (k : F) ≠ 0)
    (θ : ThetaGrp P.A P.L k (baseOver (Spec (CommRingCat.of F)))) (hd : θ.pt ^ k = 1)
    (a : Γ((baseOver (Spec (CommRingCat.of F))).left, ⊤))
    (hθ : ∀ s s', ActVal θ s s' → ∀ j, s'.f j = liftFun P.A _ a * s.f j) : θ.pt = 1 := by sorry
