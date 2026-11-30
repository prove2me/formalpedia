-- Prove2me | Theorems.hex_82.hex_9a.Thm_GlobalTheory_Amp_UEmb_idx_cases
-- name    : GlobalTheory.Amp.UEmb.idx_cases
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:11:25.670318+00:00
-- url     : https://prove2.me/theorems/829aa2fb-36d7-4548-a644-18856653f107
-- title:
--   UEmb: idx cases
-- statement:
--   The UEmb construction uses the idx cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicLeviEmbeddingHomomorphismProperties.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicLeviEmbeddingHomomorphismProperties.lean#L11-L18

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.UEmb

theorem GlobalTheory.Amp.UEmb.idx_cases {k r : ℕ} (i : Fin (2 * r + k + 1)) :
    (∃ a, i = eI k r a) ∨ (∃ m, i = mI k r m) ∨ ∃ a, i = esI k r a := by sorry
