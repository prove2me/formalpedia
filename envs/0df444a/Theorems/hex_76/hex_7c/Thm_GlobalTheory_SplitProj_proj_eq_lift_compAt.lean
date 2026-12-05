-- Prove2me | Theorems.hex_76.hex_7c.Thm_GlobalTheory_SplitProj_proj_eq_lift_compAt
-- name    : GlobalTheory.SplitProj.proj_eq_lift_compAt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:16:01.118481+00:00
-- url     : https://prove2.me/theorems/767c8d32-33f0-5c04-9332-e8ac3b34d1fa
-- title:
--   Split Proj: proj eq lift comp At
-- statement:
--   The Split Proj construction uses the proj eq lift comp At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SplitPlaceProjectionEqZeroOfPlaceComponentEqZero.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SplitPlaceProjectionEqZeroOfPlaceComponentEqZero.lean#L9-L14

import Mathlib
import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_a2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevel
import Definitions.hex_e0.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceProjectionEqZeroOfPlaceComponentEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut
open scoped TensorProduct
open GlobalTheory GlobalTheory.SplitProj

theorem GlobalTheory.SplitProj.proj_eq_lift_compAt (L : Type) [Field L] [NumberField L] (s : SplitPlace L) (x : AL L) :
    s.proj x = (Algebra.TensorProduct.lift s.i (AlgHom.id _ _) (fun _ _ => Commute.all _ _)) (compAt L s.v x) := by sorry
