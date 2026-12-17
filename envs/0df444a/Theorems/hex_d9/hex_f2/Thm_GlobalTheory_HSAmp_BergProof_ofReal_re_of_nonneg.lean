-- Prove2me | Theorems.hex_d9.hex_f2.Thm_GlobalTheory_HSAmp_BergProof_ofReal_re_of_nonneg
-- name    : GlobalTheory.HSAmp.BergProof.ofReal_re_of_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:38:06.003591+00:00
-- url     : https://prove2.me/theorems/d9f21425-e66f-5afc-92de-b4c27f8203f4
-- title:
--   Berg Proof: of Real re of nonneg
-- statement:
--   The Berg Proof construction uses the of Real re of nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BergmanFunctionTotalMassExtremal.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BergmanFunctionTotalMassExtremal.lean#L19-L21

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_b5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramIsHermitianL2EqDoubleSum
import Definitions.hex_05.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BergmanFunctionTotalMassExtremal
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.HSAmp
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.HSAmp GlobalTheory.HSAmp.BergProof

theorem GlobalTheory.HSAmp.BergProof.ofReal_re_of_nonneg {z : ℂ} (h : 0 ≤ z) : ((z.re : ℝ) : ℂ) = z := by sorry
