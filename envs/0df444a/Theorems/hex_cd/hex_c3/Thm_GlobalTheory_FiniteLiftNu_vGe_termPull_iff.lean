-- Prove2me | Theorems.hex_cd.hex_c3.Thm_GlobalTheory_FiniteLiftNu_vGe_termPull_iff
-- name    : GlobalTheory.FiniteLiftNu.vGe_termPull_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:47:46.134776+00:00
-- url     : https://prove2.me/theorems/cdc324dc-5369-59b3-b5c6-1f8c7f2e9fff
-- title:
--   Finite Lift Nu: v Ge term Pull iff
-- statement:
--   The Finite Lift Nu construction uses the v Ge term Pull iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/VGeIffExtended.lean#L107-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/VGeIffExtended.lean#L107-L129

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
variable {ϖ : V} (hϖ : Irreducible ϖ) {vK : AddValuation (FractionRing V) (WithTop ℚ)}
  (hK : ValOver ϖ (FractionRing V) vK) {v : AddValuation F (WithTop ℚ)} (hv : ValOver ϖ F v)
include hϖ hK hv

theorem GlobalTheory.FiniteLiftNu.vGe_termPull_iff (hk : 1 ≤ k) (s : FamTerm D.toPre (FractionRing V) k α) (r : ℚ) :
    VGe D F v k α (termPull D.toPre (FractionRing V) F k α s) r ↔ VGe D (FractionRing V) vK k α s r := by sorry
