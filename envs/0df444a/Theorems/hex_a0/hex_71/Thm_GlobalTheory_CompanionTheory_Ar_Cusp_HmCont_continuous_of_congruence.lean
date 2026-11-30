-- Prove2me | Theorems.hex_a0.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_HmCont_continuous_of_congruence
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.HmCont.continuous_of_congruence
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:56:10.322932+00:00
-- url     : https://prove2.me/theorems/a071c57e-f1b8-5ed1-8c42-4dbb8d3e26b3
-- title:
--   Hm Cont: continuous of congruence
-- statement:
--   The Hm Cont construction uses the continuous of congruence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ContinuousHermitianMatrixFamily.lean#L44-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ContinuousHermitianMatrixFamily.lean#L44-L69

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_a3.hex_45.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContinuousHermitianMatrixFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.HmCont
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
variable {g : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Cusp.HmCont.continuous_of_congruence {ι X : Type} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
    (T G : X → Matrix ι ι ℝ) (W : Matrix ι ι ℝ) (hT : Continuous T) (hW : W.det ≠ 0)
    (h : ∀ x, (T x)ᵀ * G x * T x = W) : Continuous G := by sorry
