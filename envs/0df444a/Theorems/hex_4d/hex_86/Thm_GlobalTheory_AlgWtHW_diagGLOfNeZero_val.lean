-- Prove2me | Theorems.hex_4d.hex_86.Thm_GlobalTheory_AlgWtHW_diagGLOfNeZero_val
-- name    : GlobalTheory.AlgWtHW.diagGLOfNeZero_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:18:50.656742+00:00
-- url     : https://prove2.me/theorems/4d86d8d5-1733-53de-a9c2-14662dd38ba0
-- title:
--   Alg Wt HW: diag GLOf Ne Zero val
-- statement:
--   The Alg Wt HW construction uses the diag GLOf Ne Zero val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTorusWeightOfPolyRepGLComplex.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTorusWeightOfPolyRepGLComplex.lean#L18-L19

import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_65.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoCharOfMulPolyDivPowStatement
import Definitions.hex_16.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LaurentPolyEvalOfLaurentStatement
import Definitions.hex_3c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LaurentMonomialOfMultiplicativeStatement
import Definitions.hex_2b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DvdTraceOfBalancedTensor
import Definitions.hex_10.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTorusWeightOfPolyRepGLComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.AlgWtHW
noncomputable section
open GlobalTheory GlobalTheory.AlgWtHW

theorem GlobalTheory.AlgWtHW.diagGLOfNeZero_val {n : ℕ} (d : Fin n → ℂ) (h : ∀ i, d i ≠ 0) :
    (diagGLOfNeZero d h).val = diagonal d := by sorry
