-- Prove2me | Theorems.hex_d7.hex_5c.Thm_GlobalTheory_SepModel_exists_nat_integral
-- name    : GlobalTheory.SepModel.exists_nat_integral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:28:50.623605+00:00
-- url     : https://prove2.me/theorems/d75c3a53-af6b-5d05-94fe-34364680099c
-- title:
--   Sep Model: exists nat integral
-- statement:
--   The Sep Model construction uses the exists nat integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CycleListPermInvariant.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CycleListPermInvariant.lean#L24-L34

import Mathlib
import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompat
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CycleListPermInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.LKInvGood
open GlobalTheory GlobalTheory.SepModel

theorem GlobalTheory.SepModel.exists_nat_integral {F : Type} [Field F] [NumberField F] (s : Finset F) :
    ∃ N : ℕ, 0 < N ∧ ∀ c ∈ s, IsIntegral ℤ ((N : F) * c) := by sorry
