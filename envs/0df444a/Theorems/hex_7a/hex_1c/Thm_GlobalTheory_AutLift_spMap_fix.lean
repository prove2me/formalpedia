-- Prove2me | Theorems.hex_7a.hex_1c.Thm_GlobalTheory_AutLift_spMap_fix
-- name    : GlobalTheory.AutLift.spMap_fix
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T01:05:18.019101+00:00
-- url     : https://prove2.me/theorems/7a1c10a1-d981-55eb-b10a-79d037c097fc
-- title:
--   Aut Lift: sp Map fix
-- statement:
--   The Aut Lift construction uses the sp Map fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsObjMapFixingDescendedPointsSubfield.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsObjMapFixingDescendedPointsSubfield.lean#L16-L21

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_15.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEtalePointOfExt
import Definitions.hex_3a.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyHomDescendsAlgClosedCharZero
import Definitions.hex_d0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSabMapOfGrpPullbackRespectingActionBundleStatement
import Definitions.hex_19.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpPullbackPointDescendsAlgClosedSubfieldStatement
import Definitions.hex_30.hex_c4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_PullGt
import Definitions.hex_c1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsObjMapFixingDescendedPointsSubfield
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AutLift

theorem GlobalTheory.AutLift.spMap_fix (K : Type) [Field K] (k₀ : Subfield K) (σ : K ≃+* K) (h : ∀ a ∈ k₀, σ a = a) :
    spMap (σ : K →+* K) ≫ spMap k₀.subtype = spMap k₀.subtype := by sorry
