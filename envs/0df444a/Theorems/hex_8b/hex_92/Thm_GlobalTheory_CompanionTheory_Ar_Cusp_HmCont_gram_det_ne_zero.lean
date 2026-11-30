-- Prove2me | Theorems.hex_8b.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_HmCont_gram_det_ne_zero
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.HmCont.gram_det_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:56:10.267101+00:00
-- url     : https://prove2.me/theorems/8b9254f6-b6ab-5956-89af-bb4dd1f6fe96
-- title:
--   Hm Cont: gram det ne zero
-- statement:
--   The Hm Cont construction uses the gram det ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ContinuousHermitianMatrixFamily.lean#L29-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ContinuousHermitianMatrixFamily.lean#L29-L42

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

theorem GlobalTheory.CompanionTheory.Ar.Cusp.HmCont.gram_det_ne_zero {Λ ι : Type} [AddCommGroup Λ] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ Λ) (form : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ) (inj : Function.Injective form) :
    (Matrix.of fun i j => form (b i) (b j)).det ≠ 0 := by sorry
