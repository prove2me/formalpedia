-- Prove2me | Theorems.hex_a6.hex_00.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_FlR_mpB
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.FlR.mpB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:02:07.007107+00:00
-- url     : https://prove2.me/theorems/a6006d69-5e75-5c18-8496-434e9fc777bb
-- title:
--   Fl R: mp B
-- statement:
--   The Fl R construction uses the mp B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightPartialFourierTwistedIntegral.lean#L92-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightPartialFourierTwistedIntegral.lean#L92-L106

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

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.FlR.mpB (ψ : AddChar F Circle) : MeasurePreserving (eqB (F := F))
    (selfDualMeasure ψ |>.prod (selfDualMeasure ψ |>.prod (selfDualMeasure ψ |>.prod (selfDualMeasure ψ)))) (mM ψ) := by sorry
