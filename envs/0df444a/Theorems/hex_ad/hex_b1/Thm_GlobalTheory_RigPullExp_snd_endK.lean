-- Prove2me | Theorems.hex_ad.hex_b1.Thm_GlobalTheory_RigPullExp_snd_endK
-- name    : GlobalTheory.RigPullExp.snd_endK
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:06:58.156156+00:00
-- url     : https://prove2.me/theorems/adb1a5ce-1836-5183-948c-2e1d96242201
-- title:
--   Rig Pull Exp: snd end K
-- statement:
--   The Rig Pull Exp construction uses the snd end K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SectionNormMultipleAgree.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SectionNormMultipleAgree.lean#L57-L61

import Mathlib
import Definitions.hex_be.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasFinOrderIff
import Definitions.hex_05.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecLinIffComb
import Definitions.hex_14.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HasGenPull
import Definitions.hex_d2.hex_8e.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsUniquePullExpands
import Definitions.hex_12.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalisedPullbackSectionExpandsFamily
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_38.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SectionNormMultipleAgree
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm IsLocalRing
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.GeneratorsCompare
open GlobalTheory GlobalTheory.RigPullExp
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  {D : DegData V (maximalIdeal V)} {A : PolAV (Spec (CommRingCat.of (FractionRing V)))}
  {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G]
  (F : Type) [Field F] [Algebra (FractionRing V) F]

theorem GlobalTheory.RigPullExp.snd_endK (φ : G ⟶ G) : (snd (TFK (R := V) F) ((Over.pullback (jK V)).obj G)).left ≫ endK φ ≫ gK =
    RigidNormaliserGenerators.cmp G F ≫ (snd (TF (R := V) F) G ≫ φ).left := by sorry
