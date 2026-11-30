-- Prove2me | Theorems.hex_55.hex_e8.Thm_P2M_GlobalTheory_ClassFin_MinVec_tpow_one__b78667daaa1f
-- name    : P2M_GlobalTheory_ClassFin_MinVec_tpow_one__b78667daaa1f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:24:56.578478+00:00
-- url     : https://prove2.me/theorems/55e82eb0-239e-4a81-aa4b-c7d2fbed2901
-- title:
--   P2 M Global Theory Class Fin Min Vec tpow one  b78667daaa1f: P2 M Global Theory Class Fin Min Vec tpow one  b78667daaa1f
-- statement:
--   The P2 M Global Theory Class Fin Min Vec tpow one  b78667daaa1f construction uses the P2 M Global Theory Class Fin Min Vec tpow one  b78667daaa1f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsMinNormTensorOfIsClosedTensorSLOrbit.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsMinNormTensorOfIsClosedTensorSLOrbit.lean#L17-L22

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

theorem P2M_GlobalTheory_ClassFin_MinVec_tpow_one__b78667daaa1f {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) :
    tpow d (1 : Matrix ι ι ℂ) = 1 := by sorry

alias «GlobalTheory».«ClassFin».«MinVec».«tpow_one'» := P2M_GlobalTheory_ClassFin_MinVec_tpow_one__b78667daaa1f
