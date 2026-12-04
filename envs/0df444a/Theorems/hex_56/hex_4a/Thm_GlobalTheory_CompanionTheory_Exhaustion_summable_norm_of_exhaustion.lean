-- Prove2me | Theorems.hex_56.hex_4a.Thm_GlobalTheory_CompanionTheory_Exhaustion_summable_norm_of_exhaustion
-- name    : GlobalTheory.CompanionTheory.Exhaustion.summable_norm_of_exhaustion
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:12:52.363487+00:00
-- url     : https://prove2.me/theorems/564a92ae-b5f0-59b5-b1fc-59082baafa32
-- title:
--   Exhaustion: summable norm of exhaustion
-- statement:
--   The Exhaustion construction uses the summable norm of exhaustion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TsumExhaustionUnramified.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TsumExhaustionUnramified.lean#L14-L19

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_dd.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TsumExhaustionUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Exhaustion
open Filter Topology
variable {α E : Type*} [NormedAddCommGroup E]

theorem GlobalTheory.CompanionTheory.Exhaustion.summable_norm_of_exhaustion {f : α → E} {C : ℕ → Finset α} (hC : Monotone C)
    (hex : ∀ a, ∃ k, a ∈ C k) {K : ℝ} (hK : ∀ k, ∑ a ∈ C k, ‖f a‖ ≤ K) :
    Summable fun a => ‖f a‖ := by sorry
