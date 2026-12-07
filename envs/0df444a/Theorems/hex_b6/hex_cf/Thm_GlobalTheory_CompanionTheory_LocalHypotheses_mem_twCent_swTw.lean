-- Prove2me | Theorems.hex_b6.hex_cf.Thm_GlobalTheory_CompanionTheory_LocalHypotheses_mem_twCent_swTw
-- name    : GlobalTheory.CompanionTheory.LocalHypotheses.mem_twCent_swTw
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:39:05.535387+00:00
-- url     : https://prove2.me/theorems/b6cf8a3a-402b-5082-bed2-1ec5e63b1125
-- title:
--   Local Hypotheses: mem tw Cent sw Tw
-- statement:
--   The Local Hypotheses construction uses the mem tw Cent sw Tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemTwCentSwTw.lean#L38-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemTwCentSwTw.lean#L38-L56

import Mathlib
import Definitions.hex_12.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_LocCompareSplit
import Definitions.hex_5d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwCentSwTw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalHypotheses
variable {H : Type} [Group H]

theorem GlobalTheory.CompanionTheory.LocalHypotheses.mem_twCent_swTw (σ : H →* H) (hσ : ∀ g, σ (σ g) = g) (d d' : H) (g : H × H) :
    g ∈ twCent (swTw σ) (d, d') ↔
      g.1 ∈ twCent (MonoidHom.id H) (d * σ d') ∧ g.2 = d' * σ g.1 * d'⁻¹ := by sorry
