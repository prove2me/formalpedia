-- Prove2me | Theorems.hex_5b.hex_57.Thm_GlobalTheory_HoweR_FactorAct_actAt_locU
-- name    : GlobalTheory.HoweR.FactorAct.actAt_locU
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:10:04.812428+00:00
-- url     : https://prove2.me/theorems/5b579f48-f645-5b75-97d5-f5fa62af6d10
-- title:
--   Factor Act: act At loc U
-- statement:
--   The Factor Act construction uses the act At loc U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsGoodGlRepPiTensorActionAtFactorAndCommute.lean#L73-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsGoodGlRepPiTensorActionAtFactorAndCommute.lean#L73-L84

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_48.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyBlockUnitaryOfISupIntertwinerRangeStatement
import Definitions.hex_51.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGoodGlRepPiTensorActionAtFactorAndCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
open GlobalTheory GlobalTheory.HoweR GlobalTheory.HoweR.FactorAct
variable {T : Type} [Fintype T] [DecidableEq T] {V : T → Type} [∀ w, AddCommGroup (V w)] [∀ w, Module ℂ (V w)]
variable {p q : ℕ}

theorem GlobalTheory.HoweR.FactorAct.actAt_locU (w : T) {a : Mat p q →ₗ[ℂ] Module.End ℂ (V w)} (h : LocU (fun c : Ix p q => c.isLeft) (units a)) :
    LocU (fun c : Ix p q => c.isLeft) (units (actAt w a)) := by sorry
