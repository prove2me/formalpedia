-- Prove2me | Theorems.hex_c6.hex_da.Thm_P2M_GlobalTheory_ClassFin_MinVec_tpow_mul__9ef161ee57cb
-- name    : P2M_GlobalTheory_ClassFin_MinVec_tpow_mul__9ef161ee57cb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:24:59.250171+00:00
-- url     : https://prove2.me/theorems/c6dac609-933e-48dd-b2b2-dc14e92face8
-- title:
--   P2 M Global Theory Class Fin Min Vec tpow mul  9ef161ee57cb: P2 M Global Theory Class Fin Min Vec tpow mul  9ef161ee57cb
-- statement:
--   The P2 M Global Theory Class Fin Min Vec tpow mul  9ef161ee57cb construction uses the P2 M Global Theory Class Fin Min Vec tpow mul  9ef161ee57cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsMinNormTensorOfIsClosedTensorSLOrbit.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsMinNormTensorOfIsClosedTensorSLOrbit.lean#L9-L15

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

theorem P2M_GlobalTheory_ClassFin_MinVec_tpow_mul__9ef161ee57cb {ι : Type} [Fintype ι] (d : ℕ) (x y : Matrix ι ι ℂ) :
    tpow d (x * y) = tpow d x * tpow d y := by sorry

alias «GlobalTheory».«ClassFin».«MinVec».«tpow_mul'» := P2M_GlobalTheory_ClassFin_MinVec_tpow_mul__9ef161ee57cb
