-- Prove2me | Theorems.hex_8f.hex_d2.Thm_GlobalTheory_K5_OnDVR_adjoin_eq_top_of_basis
-- name    : GlobalTheory.K5.OnDVR.adjoin_eq_top_of_basis
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:44:26.624264+00:00
-- url     : https://prove2.me/theorems/8fd20111-8cb3-4f06-a99b-cebc6bbbb407
-- title:
--   On DVR: adjoin eq top of basis
-- statement:
--   The On DVR construction uses the adjoin eq top of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsDiscreteValuationRingCyclotomicTowerLevel.lean#L228-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsDiscreteValuationRingCyclotomicTowerLevel.lean#L228-L240

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_cd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedLaurentIsDVRStatementStatement
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOnZetaPowMulQPowStatement
import Definitions.hex_ae.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingCyclotomicTowerLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.OnDVR
open Polynomial GlobalTheory.K5
variable (p : ℕ) [Fact p.Prime]

theorem GlobalTheory.K5.OnDVR.adjoin_eq_top_of_basis {R S ι κ : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (b : Module.Basis (ι × κ) R S) (x y : S) (u : ι → ℕ) (v : κ → ℕ)
    (hb : ∀ i j, b (i, j) = x ^ u i * y ^ v j) : Algebra.adjoin R {x, y} = ⊤ := by sorry
