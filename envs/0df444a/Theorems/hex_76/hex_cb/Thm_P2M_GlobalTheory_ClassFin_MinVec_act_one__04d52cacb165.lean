-- Prove2me | Theorems.hex_76.hex_cb.Thm_P2M_GlobalTheory_ClassFin_MinVec_act_one__04d52cacb165
-- name    : P2M_GlobalTheory_ClassFin_MinVec_act_one__04d52cacb165
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:24:49.93667+00:00
-- url     : https://prove2.me/theorems/76cb145b-40f9-4c98-82d2-64e7ea42f6bf
-- title:
--   P2 M Global Theory Class Fin Min Vec act one  04d52cacb165: P2 M Global Theory Class Fin Min Vec act one  04d52cacb165
-- statement:
--   The P2 M Global Theory Class Fin Min Vec act one  04d52cacb165 construction uses the P2 M Global Theory Class Fin Min Vec act one  04d52cacb165 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsMinNormTensorOfIsClosedTensorSLOrbit.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsMinNormTensorOfIsClosedTensorSLOrbit.lean#L30-L34

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_94.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsMinNormTensorOfIsClosedTensorSLOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.MinVec

theorem P2M_GlobalTheory_ClassFin_MinVec_act_one__04d52cacb165 {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (d : Fin m → ℕ) (v : TIdx ι d → ℂ) :
    act d v 1 = v := by sorry

alias «GlobalTheory».«ClassFin».«MinVec».«act_one'» := P2M_GlobalTheory_ClassFin_MinVec_act_one__04d52cacb165
