-- Prove2me | Theorems.hex_65.hex_fa.Thm_GlobalTheory_DefDoubling_cosetSum_io
-- name    : GlobalTheory.DefDoubling.cosetSum_io
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:35:47.135777+00:00
-- url     : https://prove2.me/theorems/65fa204d-46b8-5ce1-8ade-27cda15f2d5d
-- title:
--   Def Doubling: coset Sum io
-- statement:
--   The Def Doubling construction uses the coset Sum io property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolValueAtIntegralOfExpansion.lean#L41-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolValueAtIntegralOfExpansion.lean#L41-L49

import Mathlib
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Definitions.hex_f0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolValueAtIntegralOfExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefDoubling
open MeasureTheory Filter Topology Set GlobalTheory.Eis GlobalTheory.Cont GlobalTheory.Doubling GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal NNReal
variable {G G₂ : Type} [Group G] [Group G₂] (i : G × G →* G₂) {P Γ₂ : Subgroup G₂} {Γ : Subgroup G} {r : Γ → Γ₂}

theorem GlobalTheory.DefDoubling.cosetSum_io {Φ : G₂ → ℂ} (hΦ : LeftInv (P ⊓ Γ₂) Φ) (hri : ∀ δ, (r δ : G₂) = i (1, δ))
    (hr : Function.Bijective fun δ => mk (P.subgroupOf Γ₂) (r δ)) (h x : G) :
    cosetSum P Γ₂ Φ (i (h, x)) = ∑' δ : Γ, Φ (i (h, δ * x)) ∧
      (CosetConv P Γ₂ Φ (i (h, x)) ↔ Summable fun δ : Γ => ‖Φ (i (h, δ * x))‖) := by sorry
