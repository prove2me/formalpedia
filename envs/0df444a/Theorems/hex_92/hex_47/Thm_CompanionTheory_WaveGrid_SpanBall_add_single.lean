-- Prove2me | Theorems.hex_92.hex_47.Thm_CompanionTheory_WaveGrid_SpanBall_add_single
-- name    : CompanionTheory.WaveGrid.SpanBall.add_single
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:29:32.840689+00:00
-- url     : https://prove2.me/theorems/9247b40e-dd88-5f1d-9778-47b476f2662a
-- title:
--   Span Ball: add single
-- statement:
--   The Span Ball construction uses the add single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/SpanBall.lean#L71-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/SpanBall.lean#L71-L76

import Definitions.hex_82.hex_bd.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_Letter
import Definitions.hex_31.hex_9e.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_Assemble
import Definitions.hex_75.hex_6e.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_GeneratingFunctionPolynomial
import Definitions.hex_79.hex_f2.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_SpanBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.SpanBall
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P PI.UpqRep Matrix CompanionTheory.LimBd.Main CompanionTheory.LimBd.SchurHpk
open scoped InnerProductSpace

theorem CompanionTheory.WaveGrid.SpanBall.add_single {n : ℕ} (μ : Fin n → ℝ) (s : Fin n) :
    μ + Pi.single s 1 = fun a => μ a + ((Pi.single s 1 : Fin n → ℤ) a : ℝ) := by sorry
