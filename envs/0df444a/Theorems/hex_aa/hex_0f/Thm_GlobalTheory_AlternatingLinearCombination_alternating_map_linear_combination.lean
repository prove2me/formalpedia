-- Prove2me | Theorems.hex_aa.hex_0f.Thm_GlobalTheory_AlternatingLinearCombination_alternating_map_linear_combination
-- name    : GlobalTheory.AlternatingLinearCombination.alternating_map_linear_combination
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:38:57.117822+00:00
-- url     : https://prove2.me/theorems/aa0fc9d1-da70-4fa9-a5ef-cc7113f22ecb
-- title:
--   Alternating Linear Combination: alternating map linear combination
-- statement:
--   The Alternating Linear Combination construction uses the alternating map linear combination property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingMapLinearCombination.lean#L5-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingMapLinearCombination.lean#L5-L25

import Mathlib
import Definitions.hex_ff.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingMapLinearCombination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AlternatingLinearCombination

theorem GlobalTheory.AlternatingLinearCombination.alternating_map_linear_combination {L M N : Type} [Field L] [AddCommGroup M] [Module L M]
    [AddCommGroup N] [Module L N] {n : ℕ} (f : M [⋀^Fin n]→ₗ[L] N) (g : Fin n → M)
    (a : Fin n → Fin n → L) :
    (f fun i => ∑ l : Fin n, a i l • g l) = Matrix.det (Matrix.of a) • f g := by sorry
