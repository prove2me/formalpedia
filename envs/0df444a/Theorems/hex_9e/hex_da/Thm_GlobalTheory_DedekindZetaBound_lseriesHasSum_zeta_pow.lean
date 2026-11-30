-- Prove2me | Theorems.hex_9e.hex_da.Thm_GlobalTheory_DedekindZetaBound_lseriesHasSum_zeta_pow
-- name    : GlobalTheory.DedekindZetaBound.lseriesHasSum_zeta_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:55:06.954225+00:00
-- url     : https://prove2.me/theorems/9eda2e78-2258-535d-8c51-9c859b689736
-- title:
--   Dedekind Zeta Bound: lseries Has Sum zeta pow
-- statement:
--   The Dedekind Zeta Bound construction uses the lseries Has Sum zeta pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneLeDedekindZetaRealValueAndLeZetaPow.lean#L18-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneLeDedekindZetaRealValueAndLeZetaPow.lean#L18-L37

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

theorem GlobalTheory.DedekindZetaBound.lseriesHasSum_zeta_pow {s : ℂ} (hs : 1 < s.re) (k : ℕ) :
    LSeriesHasSum (fun n => (((ArithmeticFunction.zeta ^ k : ArithmeticFunction ℕ) n : ℕ) : ℂ)) s
      (riemannZeta s ^ k) := by sorry
