-- Prove2me | Theorems.hex_4b.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_HmCont_cvec_dot_realBlock
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.HmCont.cvec_dot_realBlock
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:56:10.315337+00:00
-- url     : https://prove2.me/theorems/4b21ed3b-f7be-5512-a2ff-5f92d54e9ff5
-- title:
--   Hm Cont: cvec dot real Block
-- statement:
--   The Hm Cont construction uses the cvec dot real Block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ContinuousHermitianMatrixFamily.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ContinuousHermitianMatrixFamily.lean#L18-L27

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

theorem GlobalTheory.CompanionTheory.Ar.Cusp.HmCont.cvec_dot_realBlock (H : Matrix (Fin g) (Fin g) ℂ) (z w : Fin g → ℂ) :
    cvec z ⬝ᵥ realBlock H *ᵥ cvec w = (z ⬝ᵥ H *ᵥ star w).im := by sorry
