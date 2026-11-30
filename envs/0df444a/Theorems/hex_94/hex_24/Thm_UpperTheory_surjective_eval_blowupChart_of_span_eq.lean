-- Prove2me | Theorems.hex_94.hex_24.Thm_UpperTheory_surjective_eval_blowupChart_of_span_eq
-- name    : UpperTheory.surjective_eval_blowupChart_of_span_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:32:50.805145+00:00
-- url     : https://prove2.me/theorems/9424675b-5081-447a-8b2f-3517140c32b2
-- title:
--   Upper Theory: surjective eval blowup Chart of span eq
-- statement:
--   The Upper Theory construction uses the surjective eval blowup Chart of span eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/SurjectiveEvalBlowupChartOfSpanEq.lean#L44-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/SurjectiveEvalBlowupChartOfSpanEq.lean#L44-L90

import Definitions.hex_8c.hex_17.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowup
import Definitions.hex_ef.hex_08.Def_Development_AutomorphicArithmetic_WhittakerHecke_SurjectiveEvalBlowupChartOfSpanEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open FunctorialResolution.Blowup
open UpperTheory.ChartGen

theorem UpperTheory.surjective_eval_blowupChart_of_span_eq :
    ∀ {R : Type} [CommRing R] (I : Ideal R) {M : ℕ} (a : Fin (M + 1) → ↥I), Ideal.span (Set.range fun l => (a l : R)) = I → ∀ m : Fin (M + 1), Function.Surjective (MvPolynomial.eval₂Hom (chartRingHom I (a m)) (fun l => chartFraction I (a m) (a l))) := by sorry
