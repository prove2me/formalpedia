-- Prove2me | Theorems.hex_5a.hex_17.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Slice_hcs_comp
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Slice.hcs_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:51:09.848722+00:00
-- url     : https://prove2.me/theorems/5a179b8a-55f2-5a99-bdd0-9bc8b1784a31
-- title:
--   Slice: hcs comp
-- statement:
--   The Slice construction uses the hcs comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftPartialFourierTwistedIntegral.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftPartialFourierTwistedIntegral.lean#L26-L30

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_5e.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftPartialFourierTwistedIntegral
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Slice
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Slice.hcs_comp {X : Type} [TopologicalSpace X] [T2Space X] {p : Matrix (Fin 2) (Fin 2) F → ℂ}
    (hp : HasCompactSupport p) (ι : X → Matrix (Fin 2) (Fin 2) F) (r : Matrix (Fin 2) (Fin 2) F → X)
    (hι : Continuous ι) (hr : Continuous r) (h : Function.LeftInverse r ι) :
    HasCompactSupport (fun x => p (ι x)) := by sorry
