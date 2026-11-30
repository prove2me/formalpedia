-- Prove2me | Theorems.hex_a6.hex_9c.Thm_P2M_GlobalTheory_ClassFin_MinVec_act_mul__0a3800f55e42
-- name    : P2M_GlobalTheory_ClassFin_MinVec_act_mul__0a3800f55e42
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:25:10.957994+00:00
-- url     : https://prove2.me/theorems/a69c0dc1-7d32-4324-a816-4768d7ea4f0f
-- title:
--   P2 M Global Theory Class Fin Min Vec act mul  0a3800f55e42: P2 M Global Theory Class Fin Min Vec act mul  0a3800f55e42
-- statement:
--   The P2 M Global Theory Class Fin Min Vec act mul  0a3800f55e42 construction uses the P2 M Global Theory Class Fin Min Vec act mul  0a3800f55e42 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsMinNormTensorOfIsClosedTensorSLOrbit.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsMinNormTensorOfIsClosedTensorSLOrbit.lean#L24-L28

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

theorem P2M_GlobalTheory_ClassFin_MinVec_act_mul__0a3800f55e42 {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (d : Fin m → ℕ) (v : TIdx ι d → ℂ)
    (x y : Matrix ι ι ℂ) : act d (act d v x) y = act d v (x * y) := by sorry

alias «GlobalTheory».«ClassFin».«MinVec».«act_mul'» := P2M_GlobalTheory_ClassFin_MinVec_act_mul__0a3800f55e42
