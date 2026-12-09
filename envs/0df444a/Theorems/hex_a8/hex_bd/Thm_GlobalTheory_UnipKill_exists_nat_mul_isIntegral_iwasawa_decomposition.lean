-- Prove2me | Theorems.hex_a8.hex_bd.Thm_GlobalTheory_UnipKill_exists_nat_mul_isIntegral_iwasawa_decomposition
-- name    : GlobalTheory.UnipKill.exists_nat_mul_isIntegral_iwasawa_decomposition
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T00:45:09.025583+00:00
-- url     : https://prove2.me/theorems/a8bda9b5-0c6b-59e0-aadc-cfdfbdb1f8d1
-- title:
--   Unip Kill: exists nat mul is Integral iwasawa decomposition
-- statement:
--   The Unip Kill construction uses the exists nat mul is Integral iwasawa decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNatMulIsIntegralIwasawaDecomposition.lean#L7-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNatMulIsIntegralIwasawaDecomposition.lean#L7-L17

import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_f0.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatMulIsIntegralIwasawaDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD NumberField GlobalTheory.UnipKill
open GlobalTheory GlobalTheory.UnipKill

theorem GlobalTheory.UnipKill.exists_nat_mul_isIntegral_iwasawa_decomposition (E : Type) [Field E] [NumberField E] (c : E) :
    ∃ a : ℕ, 0 < a ∧ IsIntegral ℤ ((a : E) * c) := by sorry
