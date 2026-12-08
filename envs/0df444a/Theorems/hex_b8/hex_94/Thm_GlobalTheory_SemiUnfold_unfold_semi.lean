-- Prove2me | Theorems.hex_b8.hex_94.Thm_GlobalTheory_SemiUnfold_unfold_semi
-- name    : GlobalTheory.SemiUnfold.unfold_semi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:50:54.411138+00:00
-- url     : https://prove2.me/theorems/b894f264-263e-5b3b-8674-746fc818f07b
-- title:
--   Semi Unfold: unfold semi
-- statement:
--   The Semi Unfold construction uses the unfold semi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/SemiUnfold.lean#L202-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/SemiUnfold.lean#L202-L253

import Mathlib
import Definitions.hex_0f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantSemi
import Definitions.hex_57.hex_d8.Def_Development_AutomorphicArithmetic_LocalEmbeddings_SemiUnfold
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.Unf.SemiFd GlobalTheory.SemiMean
open scoped Pointwise ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SemiUnfold
variable {G K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
  [SecondCountableTopology K] [T2Space K] [MeasurableSpace K] [BorelSpace K]

theorem GlobalTheory.SemiUnfold.unfold_semi (Γ N : Subgroup G) [DiscreteTopology Γ] [Countable Γ] (hN : IsClosed (N : Set G)) (s : K →* G)
    (hs : Continuous s) (hc : ∀ n ∈ N, ∀ h, s h * n * (s h)⁻¹ ∈ N)
    (hinj : ∀ n ∈ N, ∀ n' ∈ N, ∀ h h', n * s h = n' * s h' → n = n' ∧ h = h')
    (ΓK : Subgroup K) [Countable ΓK] (hrat : ∀ n ∈ N, ∀ h, n * s h ∈ Γ ↔ n ∈ Γ ∧ h ∈ ΓK)
    (P : Subgroup G) (hPe : P = N ⊔ s.range) (hP : IsClosed (P : Set G))
    (μ : Measure K) [μ.IsHaarMeasure] (𝓕 : Set K) (h𝓕 : IsFundamentalDomain ΓK 𝓕 μ) (h1 : μ 𝓕 = 1)
    (ν : Measure N) [ν.IsHaarMeasure] (𝓝 : Set N) (h𝓝 : IsFundamentalDomain (Γ.subgroupOf N) 𝓝 ν) (k1 : ν 𝓝 = 1)
    (μ' : Measure P) (𝓕' : Set P) (hμ' : μ'.IsHaarMeasure)
    (h𝓕' : IsFundamentalDomain (Γ.subgroupOf P) 𝓕' μ') (h1' : μ' 𝓕' = 1)
    (φ : G → ℂ) (hφ : Measurable φ) (hφi : ∀ γ ∈ Γ, γ ∈ N → ∀ x, φ (γ * x) = φ x) (C : ℝ)
    (hC : ∀ x ∈ P, Summable (fun k : ΓK => ‖φ (s k * x)‖) ∧ ∑' k : ΓK, ‖φ (s k * x)‖ ≤ C) :
    Integrable (fun h => ∫ n in 𝓝, φ (n.1 * s h) ∂ν) μ ∧
      ∫ r in 𝓕', ∑' k : ΓK, φ (s k * r.1) ∂μ' = ∫ h, ∫ n in 𝓝, φ (n.1 * s h) ∂ν ∂μ := by sorry
