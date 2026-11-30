-- Prove2me | Theorems.hex_4b.hex_b3.Thm_GlobalTheory_DensityOneTriv_exp_le_norm_of_hasProd
-- name    : GlobalTheory.DensityOneTriv.exp_le_norm_of_hasProd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:47:21.66877+00:00
-- url     : https://prove2.me/theorems/4bb3b6a5-beaf-555c-ab50-536e8f8dedcd
-- title:
--   Density One Triv: exp le norm of has Prod
-- statement:
--   The Density One Triv construction uses the exp le norm of has Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrivialOfDensityOne.lean#L72-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrivialOfDensityOne.lean#L72-L105

import Mathlib
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TrivialOfDensityOne
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeLEntireAndNonzeroAtOneHolds
import Definitions.hex_39.hex_01.Def_GroundTheory_GlobalFields_TateThesis_PrimeZetaPole
import Definitions.hex_69.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivialOfDensityOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Host (HChar)
noncomputable section
open GlobalTheory GlobalTheory.DensityOneTriv
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.DensityOneTriv.exp_le_norm_of_hasProd {ψ : HChar L} (hu : ψ.IsUnitary) {S : Set (HeightOneSpectrum (𝓞 L))}
    (hS : ∀ P ∈ S, ψ.UnrAt P ∧ ψ.val P = 1) {s : ℝ} (hs : 1 < s) {a : ℂ}
    (ha : HasProd (GlobalTheory.CMVal.eulerFactor ψ (s : ℂ)) a) :
    Real.exp (2 * NumberField.Set.primeIdealZetaSum S s -
      NumberField.Set.primeIdealZetaSum (Set.univ : Set (HeightOneSpectrum (𝓞 L))) s) ≤ ‖a‖ := by sorry
