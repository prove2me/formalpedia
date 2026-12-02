-- Prove2me | Theorems.hex_c1.hex_09.Thm_GlobalTheory_OTY_extension_values_at_zeros
-- name    : GlobalTheory.OTY.extension_values_at_zeros
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:04:15.403344+00:00
-- url     : https://prove2.me/theorems/c109bb4f-6d87-5236-abcf-dd4bfd837db1
-- title:
--   OTY: extension values at zeros
-- statement:
--   The OTY construction uses the extension values at zeros property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtensionAcrossHypersurfaceValuesAtZeros.lean#L15-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtensionAcrossHypersurfaceValuesAtZeros.lean#L15-L306

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_bd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNsqCanonicalAddChartPartStatement
import Definitions.hex_19.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableNsqExtendAndPsiStatement
import Definitions.hex_62.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAtSimpleZeroOfWeightedSqIntegrableStatement
import Definitions.hex_33.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenAtlasSectionNonvanishingSetAndMemIffStatement
import Definitions.hex_cf.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_L2ExtensionAcrossDenseNonvanishingStatement
import Definitions.hex_bc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureComplNonvanishingSetEqZeroOfDenseStatement
import Definitions.hex_23.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionAcrossHypersurfaceValuesAtZeros
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff

theorem GlobalTheory.OTY.extension_values_at_zeros : ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] (ι La : Type) [AddCommGroup La] (A : WeightedAtlas n Y ι La), 1 ≤ n → ∀ (E L : La) (s : Fin n → ι → Y → ℂ), (∀ k, A.IsSec L (s k)) → ∀ hS : (A.zeroSet s).Finite, (∀ P ∈ A.zeroSet s, jacAt A s P ≠ 0) → (∀ y, A.sqn L s y ≤ 1) → ∀ δ : ℝ, 0 < δ → ∀ (Λ : La) (τ : ι → Y → ℂ), A.IsSec Λ τ → Dense (nz A τ) → ∀ (Ω : Set Y) (h : ι → Y → ℂ) (T : ℝ) (θ : ℝ → ℝ), (IsOpen Ω ∧ A.IsSecOn (A.kap + E) Ω h ∧ (∀ i y, y ∉ Ω → h i y = 0)) → A.zeroSet s ⊆ Ω → IsCut T θ → ∫⁻ y, ENNReal.ofReal (A.nsq (A.kap + E) h y) ∂A.mu < ⊤ → ∀ F : ι → Y → ℂ, A.IsSecOn (A.kap + E) (nz A τ) F → ∫⁻ y in nz A τ, ENNReal.ofReal (A.nsq (A.kap + E) (fun i x => (θ (δ * psi A L s x) : ℂ) * h i x - F i x) y * (wT T (δ * psi A L s y) * Real.exp (-psi A L s y))) ∂A.mu < ⊤ → ∃ G : ι → Y → ℂ, A.IsSec (A.kap + E) G ∧ (∀ i y, y ∈ nz A τ → y ∈ (A.chart i).source → G i y = F i y) ∧ ∀ P ∈ A.zeroSet s, G (A.pick P) P = h (A.pick P) P := by sorry
