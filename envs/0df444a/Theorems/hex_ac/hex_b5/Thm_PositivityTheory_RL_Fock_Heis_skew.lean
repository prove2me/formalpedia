-- Prove2me | Theorems.hex_ac.hex_b5.Thm_PositivityTheory_RL_Fock_Heis_skew
-- name    : PositivityTheory.RL.Fock.Heis.skew
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:05:13.013026+00:00
-- url     : https://prove2.me/theorems/acb5b0d5-b40e-5e5a-a1a9-b1ccacf67310
-- title:
--   Heis: skew
-- statement:
--   The Heis construction uses the skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLFock.lean#L372-L381
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLFock.lean#L372-L381

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_ed.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExp
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap LineDeriv
open MeasureTheory Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Fock
open PositivityTheory.RL.Fock.Heis
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Type} [Fintype L] (H : Heis V L)
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

theorem PositivityTheory.RL.Fock.Heis.skew (c : L → ℂ) (f g : 𝓢(V, ℂ)) :
    ∫ x, star (f x) * H.D c g x ∂μ = -∫ x, star (H.D c f x) * g x ∂μ := by sorry
