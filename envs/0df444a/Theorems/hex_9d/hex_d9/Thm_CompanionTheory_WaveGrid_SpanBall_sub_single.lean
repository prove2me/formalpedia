-- Prove2me | Theorems.hex_9d.hex_d9.Thm_CompanionTheory_WaveGrid_SpanBall_sub_single
-- name    : CompanionTheory.WaveGrid.SpanBall.sub_single
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:29:50.920337+00:00
-- url     : https://prove2.me/theorems/9dd9864b-eeef-56f8-a5c1-8ccb99e3ca72
-- title:
--   Span Ball: sub single
-- statement:
--   The Span Ball construction uses the sub single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/SpanBall.lean#L78-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/SpanBall.lean#L78-L83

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

theorem CompanionTheory.WaveGrid.SpanBall.sub_single {n : ℕ} (μ : Fin n → ℝ) (s : Fin n) :
    μ - Pi.single s 1 = fun a => μ a + ((-(Pi.single s 1 : Fin n → ℤ)) a : ℝ) := by sorry
