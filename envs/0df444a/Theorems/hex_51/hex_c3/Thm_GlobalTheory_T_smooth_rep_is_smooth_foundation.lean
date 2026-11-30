-- Prove2me | Theorems.hex_51.hex_c3.Thm_GlobalTheory_T_smooth_rep_is_smooth_foundation
-- name    : GlobalTheory.T.smooth_rep_is_smooth_foundation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:45:00.79106+00:00
-- url     : https://prove2.me/theorems/51c3212a-cd9f-58b9-b1cf-4622da739b8d
-- title:
--   T: smooth rep is smooth foundation
-- statement:
--   The T construction uses the smooth rep is smooth foundation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothRepIsSmoothFoundationStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothRepIsSmoothFoundationStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ce.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothRepIsSmoothFoundation
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_96.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothRepIsSmoothFoundationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.smooth_rep_is_smooth_foundation : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], ∀ (N : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V), IsSmooth π → GroundTheory.Automorphic.IsSmooth π := by sorry
