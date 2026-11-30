-- Prove2me | Theorems.hex_87.hex_a0.Thm_GlobalTheory_DedekindZetaBound_term_eq_ofReal
-- name    : GlobalTheory.DedekindZetaBound.term_eq_ofReal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:28:25.205086+00:00
-- url     : https://prove2.me/theorems/87a0d4d9-2dc3-5e4b-aa7a-15b7e556c174
-- title:
--   Dedekind Zeta Bound: term eq of Real
-- statement:
--   The Dedekind Zeta Bound construction uses the term eq of Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneLeDedekindZetaRealValueAndLeZetaPow.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneLeDedekindZetaRealValueAndLeZetaPow.lean#L9-L16

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_8c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIdealInClassOfNormLeSqrtDiscr
import Definitions.hex_9d.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeDedekindZetaRealValueAndLeZetaPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.DedekindZetaBound

theorem GlobalTheory.DedekindZetaBound.term_eq_ofReal (a : ℕ → ℕ) {l : ℕ} (hl : 2 ≤ l) (n : ℕ) :
    LSeries.term (fun n => (a n : ℂ)) (l : ℂ) n = (((a n : ℝ) * ((n : ℝ) ^ l)⁻¹ : ℝ) : ℂ) := by sorry
