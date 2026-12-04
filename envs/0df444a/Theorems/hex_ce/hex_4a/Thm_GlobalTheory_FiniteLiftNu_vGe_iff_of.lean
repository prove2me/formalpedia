-- Prove2me | Theorems.hex_ce.hex_4a.Thm_GlobalTheory_FiniteLiftNu_vGe_iff_of
-- name    : GlobalTheory.FiniteLiftNu.vGe_iff_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:02:19.938813+00:00
-- url     : https://prove2.me/theorems/ce4ae7b4-5a58-5b30-ad97-4088c6e62427
-- title:
--   Finite Lift Nu: v Ge iff of
-- statement:
--   The Finite Lift Nu construction uses the v Ge iff of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/VGeIffExtended.lean#L69-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/VGeIffExtended.lean#L69-L80

import Mathlib
import Definitions.hex_51.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NuChain
import Definitions.hex_96.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SymmetricLiftActsRootOfUnityOnExpansions
import Definitions.hex_85.hex_27.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NuGeIffOfIsActOfOfPowEqOne
import Definitions.hex_b4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TwistingStatementsOfLaws
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfEq
import Definitions.hex_98.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSecThroughUp
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_2d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicBaseEmbedsValuationAlgebraicClosure
import Definitions.hex_7a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_VGeIffExtended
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FiniteLiftNu
open IsLocalRing ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FieldBaseChange
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {D : DegData V (maximalIdeal V)}
  {F : Type} [Field F] [Algebra (FractionRing V) F] {k : ℕ} {α : D.toPre.X}

theorem GlobalTheory.FiniteLiftNu.vGe_iff_of (v : AddValuation F (WithTop ℚ)) (p : IntTerm D k α → FamTerm D.toPre F k α)
    (hp : ∀ σ y J, Good D.toPre.P.L y J →
      sval (p σ) (𝟙 _) y J = sval σ (𝟙 _ ≫ (DegPre.prB D.toPre F).left) y J)
    (s : FamTerm D.toPre F k α) (r : ℚ) :
    VGe D F v k α s r ↔ ∃ (n : ℕ) (a : Fin n → F) (σ : Fin n → IntTerm D k α),
      (∀ i, ((r : ℚ) : WithTop ℚ) ≤ v (a i)) ∧ s = ∑ i, a i • p (σ i) := by sorry
