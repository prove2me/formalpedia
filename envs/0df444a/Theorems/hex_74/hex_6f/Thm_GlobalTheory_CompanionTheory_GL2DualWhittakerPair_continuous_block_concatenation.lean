-- Prove2me | Theorems.hex_74.hex_6f.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_continuous_block_concatenation
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.continuous_block_concatenation
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:51:15.7757+00:00
-- url     : https://prove2.me/theorems/746ff188-5883-5fd1-97b9-43dc1387d365
-- title:
--   GL2 Dual Whittaker Pair: continuous block concatenation
-- statement:
--   The GL2 Dual Whittaker Pair construction uses the continuous block concatenation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PullbackSchwartzBruhatMatrix.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PullbackSchwartzBruhatMatrix.lean#L14-L21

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.continuous_block_concatenation (A B : Matrix (Fin 2) (Fin 2) F) (v : Fin 2 → F) :
    Continuous fun M : Matrix (Fin 2) (Fin 2) F => cat3 (A * M * B) v := by sorry
