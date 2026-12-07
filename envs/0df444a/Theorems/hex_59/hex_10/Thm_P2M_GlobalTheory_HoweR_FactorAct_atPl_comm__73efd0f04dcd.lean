-- Prove2me | Theorems.hex_59.hex_10.Thm_P2M_GlobalTheory_HoweR_FactorAct_atPl_comm__73efd0f04dcd
-- name    : P2M_GlobalTheory_HoweR_FactorAct_atPl_comm__73efd0f04dcd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:07:48.586806+00:00
-- url     : https://prove2.me/theorems/591014c7-32e7-54c6-a937-14dd7415a823
-- title:
--   P2 M Global Theory Howe R Factor Act at Pl comm  73efd0f04dcd: P2 M Global Theory Howe R Factor Act at Pl comm  73efd0f04dcd
-- statement:
--   The P2 M Global Theory Howe R Factor Act at Pl comm  73efd0f04dcd construction uses the P2 M Global Theory Howe R Factor Act at Pl comm  73efd0f04dcd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsGoodGlRepPiTensorActionAtFactorAndCommute.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsGoodGlRepPiTensorActionAtFactorAndCommute.lean#L27-L33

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

theorem P2M_GlobalTheory_HoweR_FactorAct_atPl_comm__73efd0f04dcd {w w' : T} (h : w ≠ w') (L : Module.End ℂ (V w)) (L' : Module.End ℂ (V w')) (x : ⨂[ℂ] i, V i) :
    atPl w L (atPl w' L' x) = atPl w' L' (atPl w L x) := by sorry

alias «GlobalTheory».«HoweR».«FactorAct».«atPl_comm'» := P2M_GlobalTheory_HoweR_FactorAct_atPl_comm__73efd0f04dcd
