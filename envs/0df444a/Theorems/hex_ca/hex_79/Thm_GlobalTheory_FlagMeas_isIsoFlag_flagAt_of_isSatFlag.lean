-- Prove2me | Theorems.hex_ca.hex_79.Thm_GlobalTheory_FlagMeas_isIsoFlag_flagAt_of_isSatFlag
-- name    : GlobalTheory.FlagMeas.isIsoFlag_flagAt_of_isSatFlag
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:23:37.363542+00:00
-- url     : https://prove2.me/theorems/ca796a38-d3c3-5633-86c5-0146195ecd4b
-- title:
--   Flag Meas: is Iso Flag flag At of is Sat Flag
-- statement:
--   The Flag Meas construction uses the is Iso Flag flag At of is Sat Flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsTotallyIsotropicFlagComplexifiedSaturatedFlag.lean#L99-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsTotallyIsotropicFlagComplexifiedSaturatedFlag.lean#L99-L182

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_41.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsSatFlagOne
import Definitions.hex_72.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsTotallyIsotropicFlagComplexifiedSaturatedFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.FlagMeas

theorem GlobalTheory.FlagMeas.isIsoFlag_flagAt_of_isSatFlag :
    ∀ (I : AutInst) (Λ : Submodule (𝓞 I.E) (Fin I.n → I.E)) (a : ℕ) (j : Fin a → ℕ)
      (S : Fin (a + 1) → Submodule (𝓞 I.E) (Fin I.n → I.E)),
      IsSatFlag I Λ j S → ∀ v, IsIsoFlag (I.ε v) j (flagAt I S v) := by sorry
