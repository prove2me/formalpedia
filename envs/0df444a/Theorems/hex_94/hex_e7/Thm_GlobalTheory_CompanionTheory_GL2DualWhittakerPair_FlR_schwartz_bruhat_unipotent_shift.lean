-- Prove2me | Theorems.hex_94.hex_e7.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_FlR_schwartz_bruhat_unipotent_shift
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.FlR.schwartz_bruhat_unipotent_shift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:00:47.023197+00:00
-- url     : https://prove2.me/theorems/94e79f9e-2cc4-57a5-8ac4-ea6e54ef249e
-- title:
--   Fl R: schwartz bruhat unipotent shift
-- statement:
--   The Fl R construction uses the schwartz bruhat unipotent shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightPartialFourierTwistedIntegral.lean#L136-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightPartialFourierTwistedIntegral.lean#L136-L138

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_c9.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PartialFourierInversion
import Definitions.hex_cf.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightPartialFourierTwistedIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.FlR
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.FlR.schwartz_bruhat_unipotent_shift {p : Matrix (Fin 2) (Fin 2) F → ℂ} (hp : SB2 p) (t : F) :
    SB2 fun M => p ((uni2 (-t)).val * M) := by sorry
