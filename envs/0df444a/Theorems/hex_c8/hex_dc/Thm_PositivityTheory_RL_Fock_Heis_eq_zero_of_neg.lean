-- Prove2me | Theorems.hex_c8.hex_dc.Thm_PositivityTheory_RL_Fock_Heis_eq_zero_of_neg
-- name    : PositivityTheory.RL.Fock.Heis.eq_zero_of_neg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:00:16.210946+00:00
-- url     : https://prove2.me/theorems/c8dc94e4-1fdb-537e-b63a-7609cc7ad443
-- title:
--   Heis: eq zero of neg
-- statement:
--   The Heis construction uses the eq zero of neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLFock.lean#L406-L428
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLFock.lean#L406-L428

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
variable [FiniteDimensional ℝ V]

theorem PositivityTheory.RL.Fock.Heis.eq_zero_of_neg {c : L → ℂ} (hc : c ≠ 0) {f : 𝓢(V, ℂ)} (h : H.D (I • c) f = (-I) • H.D c f) : f = 0 := by sorry
