-- Prove2me | Theorems.hex_89.hex_19.Thm_GlobalTheory_CompanionTheory_SmoothClosed_tendsto_seminorm_sub
-- name    : GlobalTheory.CompanionTheory.SmoothClosed.tendsto_seminorm_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:52:52.422669+00:00
-- url     : https://prove2.me/theorems/891944e8-4537-5448-835d-92561ea9ae50
-- title:
--   Smooth Closed: tendsto seminorm sub
-- statement:
--   The Smooth Closed construction uses the tendsto seminorm sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsClosedImageOfSobolevLower.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsClosedImageOfSobolevLower.lean#L19-L24

import Mathlib
import Definitions.hex_00.hex_64.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CasselmanWallachAdm
import Definitions.hex_87.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurLemmaEquivariantPairBoundedFunctionsStatement
import Definitions.hex_cc.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CasselmanWallachOfHyp
import Definitions.hex_9e.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothVecCompleteOfUnitary
import Definitions.hex_cc.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClosedImageOfSobolevLower
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta Matrix MeasureTheory GlobalTheory.SmoothGlob
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmoothClosed

theorem GlobalTheory.CompanionTheory.SmoothClosed.tendsto_seminorm_sub {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    {q : Seminorm ℂ E} (hq : Continuous q) {u : ℕ → E} {y : E} (hu : Filter.Tendsto u Filter.atTop (nhds y)) :
    Filter.Tendsto (fun k => q (u k - y)) Filter.atTop (nhds 0) := by sorry
