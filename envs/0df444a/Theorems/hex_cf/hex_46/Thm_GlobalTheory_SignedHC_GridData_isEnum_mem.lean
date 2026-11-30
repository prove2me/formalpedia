-- Prove2me | Theorems.hex_cf.hex_46.Thm_GlobalTheory_SignedHC_GridData_isEnum_mem
-- name    : GlobalTheory.SignedHC.GridData.isEnum_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:58:24.454753+00:00
-- url     : https://prove2.me/theorems/cf46dc2b-ac50-581c-98bb-f1b40a5169b5
-- title:
--   Grid Data: is Enum mem
-- statement:
--   The Grid Data construction uses the is Enum mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParametersSpacingAndGap.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParametersSpacingAndGap.lean#L9-L12

import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_9c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParametersSpacingAndGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Theta
open GlobalTheory GlobalTheory.SignedHC GlobalTheory.SignedHC.GridData

theorem GlobalTheory.SignedHC.GridData.isEnum_mem {n : ℕ} {S : Finset (ℚ × Bool)} {lam : Fin n → ℝ} {ε : Fin n → Bool} (h : IsEnum S lam ε)
    (a : Fin n) : ∃ x ∈ S, lam a = (x.1 : ℝ) ∧ ε a = x.2 := by sorry
