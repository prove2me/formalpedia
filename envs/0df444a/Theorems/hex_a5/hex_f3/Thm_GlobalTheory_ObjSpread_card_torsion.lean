-- Prove2me | Theorems.hex_a5.hex_f3.Thm_GlobalTheory_ObjSpread_card_torsion
-- name    : GlobalTheory.ObjSpread.card_torsion
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:15:10.282603+00:00
-- url     : https://prove2.me/theorems/a5f3c5f8-9839-5f81-8d1f-505c0ca0f3a4
-- title:
--   Obj Spread: card torsion
-- statement:
--   The Obj Spread construction uses the card torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryModuliObjectSpreadNormalDomain.lean#L34-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryModuliObjectSpreadNormalDomain.lean#L34-L48

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_3a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantConditionSpreadsFromGeometricPointStatement
import Definitions.hex_22.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelIsometryOfPointStatement
import Definitions.hex_d8.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackSelf
import Definitions.hex_de.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsPELTripleOfDenseFibres
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_12.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionIsometryPrimitiveRootBijectiveModN
import Definitions.hex_40.hex_af.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TateIsometryOfFiniteLevelIsometries
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_5b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryModuliObjectSpreadNormalDomain
import Theorems.hex_a1.hex_2e.Thm_GlobalTheory_FullLevel_card_torsion
import Theorems.hex_5b.hex_73.Thm_GlobalTheory_GenericKTriv_card_torsion
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_ef.hex_ea.Thm_GlobalTheory_TorsionCover_card_torsion
import Theorems.hex_8f.hex_e1.Thm_GlobalTheory_TorsionFieldExt_card_torsion
import Theorems.hex_ce.hex_dd.Thm_GlobalTheory_TorsionUnram_card_torsion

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
noncomputable section
open GlobalTheory GlobalTheory.ObjSpread
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
variable {k : Type} [Field k] {Q : Type} [Group Q] {act : 𝓞 E → Q → Q} {e : ℕ → Q → Q → kˣ → Prop}

theorem GlobalTheory.ObjSpread.card_torsion (I : TateIso D k Q act e) {n : ℕ} (hn : 0 < n) :
    Nat.card {x : Q // x ^ n = 1} = n ^ Module.finrank ℤ D.La := by sorry
