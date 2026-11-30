-- Prove2me | Theorems.hex_8f.hex_6c.Thm_UpperTheory_isOpenEmbedding_units_val_generalLinearPi
-- name    : UpperTheory.isOpenEmbedding_units_val_generalLinearPi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:31:42.578021+00:00
-- url     : https://prove2.me/theorems/8f6c9da2-6bf7-41ba-9d7a-d004cf56dccf
-- title:
--   Upper Theory: is Open Embedding units val general Linear Pi
-- statement:
--   The Upper Theory construction uses the is Open Embedding units val general Linear Pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/IsOpenEmbeddingUnitsValGeneralLinearPi.lean#L3-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/IsOpenEmbeddingUnitsValGeneralLinearPi.lean#L3-L40

import Mathlib
import Definitions.hex_4f.hex_74.Def_Development_AutomorphicArithmetic_AdelicQuotients_IsOpenEmbeddingUnitsValGeneralLinearPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.isOpenEmbedding_units_val_generalLinearPi :
    ∀ (W : Type) [Finite W] (K : W → Type) [∀ w, NontriviallyNormedField (K w)] (n : ℕ), Topology.IsOpenEmbedding (Units.val : GL (Fin n) (∀ w, K w) → Matrix (Fin n) (Fin n) (∀ w, K w)) := by sorry
