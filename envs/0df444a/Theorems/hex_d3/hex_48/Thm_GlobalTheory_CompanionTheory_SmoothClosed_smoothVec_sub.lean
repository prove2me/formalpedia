-- Prove2me | Theorems.hex_d3.hex_48.Thm_GlobalTheory_CompanionTheory_SmoothClosed_smoothVec_sub
-- name    : GlobalTheory.CompanionTheory.SmoothClosed.smoothVec_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:53:40.745089+00:00
-- url     : https://prove2.me/theorems/d348bac1-dcda-5b2b-8891-59e03720c618
-- title:
--   Smooth Closed: smooth Vec sub
-- statement:
--   The Smooth Closed construction uses the smooth Vec sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsClosedImageOfSobolevLower.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsClosedImageOfSobolevLower.lean#L13-L17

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

theorem GlobalTheory.CompanionTheory.SmoothClosed.smoothVec_sub {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Lie : Set (Matrix (Fin n) (Fin n) ℂ)} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {u v : H}
    (hu : SmoothVec Lie σ u) (hv : SmoothVec Lie σ v) : SmoothVec Lie σ (u - v) := by sorry
