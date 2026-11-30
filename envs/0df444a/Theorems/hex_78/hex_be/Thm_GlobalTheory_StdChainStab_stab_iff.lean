-- Prove2me | Theorems.hex_78.hex_be.Thm_GlobalTheory_StdChainStab_stab_iff
-- name    : GlobalTheory.StdChainStab.stab_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:17:54.923988+00:00
-- url     : https://prove2.me/theorems/78be340b-1d51-5068-93d1-3c7100eec177
-- title:
--   Std Chain Stab: stab iff
-- statement:
--   The Std Chain Stab construction uses the stab iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TranslatedStandardChainStabilizerRadical.lean#L26-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TranslatedStandardChainStabilizerRadical.lean#L26-L38

import Mathlib
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StdMaxParabolicRadicalLeBlockUnipotentRadical
import Definitions.hex_9e.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslatedStandardChainStabilizerRadical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory GlobalTheory.StdChainStab
open Matrix
variable {K : Type} [Field K] {n m : ℕ}

theorem GlobalTheory.StdChainStab.stab_iff (b : Fin n → Fin m) (z : Matrix (Fin n) (Fin n) K) :
    (∀ j : Fin (m + 1), ∀ w, lowVec b j w → lowVec b j (z *ᵥ w)) ↔
      ∀ i c, b c < b i → z i c = 0 := by sorry
