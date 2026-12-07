-- Prove2me | Theorems.hex_82.hex_7a.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_pullback_schwartz_bruhat_M2
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.pullback_schwartz_bruhat_M2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:51:41.490529+00:00
-- url     : https://prove2.me/theorems/827af7a1-60b5-57e8-84db-766ff348bd8c
-- title:
--   GL2 Dual Whittaker Pair: pullback schwartz bruhat M2
-- statement:
--   The GL2 Dual Whittaker Pair construction uses the pullback schwartz bruhat M2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PullbackSchwartzBruhatMatrix.lean#L38-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PullbackSchwartzBruhatMatrix.lean#L38-L59

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_9b.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullbackSchwartzBruhatMatrix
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
noncomputable section

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.pullback_schwartz_bruhat_M2 : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (Φ : Matrix (Fin 2) (Fin 3) F → ℂ), Φ ∈ LFS.SB F → ∀ h z : GL (Fin 2) F, SB2 (Pf Φ h z) := by sorry
