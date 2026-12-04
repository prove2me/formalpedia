-- Prove2me | Theorems.hex_90.hex_9f.Thm_CompanionTheory_WaveGrid_SpanBall_spanBall
-- name    : CompanionTheory.WaveGrid.SpanBall.spanBall
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:29:06.470651+00:00
-- url     : https://prove2.me/theorems/909fd3b5-2ecd-58f2-bd82-599be19de8c6
-- title:
--   Span Ball: span Ball
-- statement:
--   The Span Ball construction uses the span Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/SpanBall.lean#L129-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/SpanBall.lean#L129-L156

import Definitions.hex_82.hex_bd.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_Letter
import Definitions.hex_31.hex_9e.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_Assemble
import Definitions.hex_75.hex_6e.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_GeneratingFunctionPolynomial
import Definitions.hex_79.hex_f2.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_SpanBall
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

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
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}

theorem CompanionTheory.WaveGrid.SpanBall.spanBall {t : ∀ n : ℕ, (Fin n → Bool) → ℝ} (hZ : ZuckT t) (hZd : ZuckDualT t) {lam : Fin (2 * r + k + 1) → ℝ}
    {h : ℝ} (d : ℕ) {q φ : B.Mat k r → ℂ} (hq : q ∈ Letters k r ^ d) (hφ : IsCoef k r ε lam φ)
    (hg : PI.ZuckTensor.GapAtLeast ε lam h) (hlt : t _ ε + 1 + 2 * (d : ℝ) < h) :
    q * φ ∈ spanOn k r ε lam (ball _ d) := by sorry
