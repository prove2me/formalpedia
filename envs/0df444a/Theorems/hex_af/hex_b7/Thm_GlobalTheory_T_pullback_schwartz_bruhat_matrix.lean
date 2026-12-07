-- Prove2me | Theorems.hex_af.hex_b7.Thm_GlobalTheory_T_pullback_schwartz_bruhat_matrix
-- name    : GlobalTheory.T.pullback_schwartz_bruhat_matrix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:11:07.002811+00:00
-- url     : https://prove2.me/theorems/afb72096-df37-5d05-9caa-471bb1b7d3bf
-- title:
--   T: pullback schwartz bruhat matrix
-- statement:
--   The T construction uses the pullback schwartz bruhat matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PullbackSchwartzBruhatMatrixStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PullbackSchwartzBruhatMatrixStatement.lean#L7-L8

import Mathlib
import Definitions.hex_9b.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullbackSchwartzBruhatMatrix
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_7e.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullbackSchwartzBruhatMatrixStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pullback_schwartz_bruhat_matrix : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (Φ : Matrix (Fin 2) (Fin 3) F → ℂ), Φ ∈ LFS.SB F → ∀ h z : GL (Fin 2) F, SB2 (Pf Φ h z) := by sorry
