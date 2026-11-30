-- Prove2me | Theorems.hex_78.hex_a5.Thm_GlobalTheory_DefDoubling_tsum_enorm_term_mul_left
-- name    : GlobalTheory.DefDoubling.tsum_enorm_term_mul_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:04:32.793125+00:00
-- url     : https://prove2.me/theorems/78a56dd6-a916-55fb-a1a9-c1960910ba9a
-- title:
--   Def Doubling: tsum enorm term mul left
-- statement:
--   The Def Doubling construction uses the tsum enorm term mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TsumEnormTermMulLeft.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TsumEnormTermMulLeft.lean#L20-L22

import Mathlib
import Definitions.hex_f0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolValueAtIntegralOfExpansion
import Definitions.hex_00.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateEqSumOfIsKFinite
import Definitions.hex_01.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TsumEnormTermMulLeft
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
variable {G G₂ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
  {i : G × G →* G₂} {P Γ₂ K₂ : Subgroup G₂} {Γ K : Subgroup G} [Countable Γ] {r : Γ → Γ₂}
  {μ : Measure G} [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] {𝓕 : Set G} {A : Finset G}
  {ι : Type} [Fintype ι] {kk : ι → G₂} {cc : ι → G₂ → ℂ}

theorem GlobalTheory.DefDoubling.tsum_enorm_term_mul_left {Φ : G₂ → ℂ} (hΦ : LeftInv (P ⊓ Γ₂) Φ) {γ : G₂} (hγ : γ ∈ Γ₂) (g : G₂) :
    ∑' q, ‖term P Γ₂ Φ (γ * g) q‖ₑ = ∑' q, ‖term P Γ₂ Φ g q‖ₑ := by sorry
