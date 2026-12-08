-- Prove2me | Theorems.hex_b3.hex_05.Thm_GlobalTheory_KAvg_lintegral_K_mul_right
-- name    : GlobalTheory.KAvg.lintegral_K_mul_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T03:16:58.461812+00:00
-- url     : https://prove2.me/theorems/b305c20c-f9ee-5f1b-b0c2-484c4c9763cd
-- title:
--   KAvg: lintegral K mul right
-- statement:
--   The KAvg construction uses the lintegral K mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousFunctionStabilizerIntegral.lean#L20-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousFunctionStabilizerIntegral.lean#L20-L103

import Mathlib
import Definitions.hex_de.hex_cc.Def_GroundTheory_AutomorphicForms_HaarSK
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleTop
import Definitions.hex_1d.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitBasisCompl
import Definitions.hex_22.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviLiftOfAdaptedPlane
import Definitions.hex_2d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentFundamentalDomainExists
import Definitions.hex_dd.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicUnitaryFiniteInfiniteSplit
import Definitions.hex_63.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHaarRightInvariant
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_a0.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousFunctionStabilizerIntegral
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KAvg
open MeasureTheory Topology
open scoped NNReal ENNReal Pointwise

theorem GlobalTheory.KAvg.lintegral_K_mul_right {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace T]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (K : Subgroup G) (hK : IsCompact (K : Set G))
    (κ : Measure K) (τ : Measure T) (π : T → G) (hπ : Measurable π) (d : T → ℝ≥0∞) (c : ℝ≥0∞) (hc0 : c ≠ 0) (hcT : c ≠ ⊤)
    (hform : ∀ φ : G → ℝ≥0∞, Measurable φ → ∫⁻ g, φ g ∂μ = c * ∫⁻ k, ∫⁻ t, φ (π t * k.1) * d t ∂τ ∂κ)
    (hinv : ∀ g, ∃ k ∈ K, ∀ f : G → ℝ≥0∞, Measurable f → ∫⁻ t, f (π t * g) ∂τ = ∫⁻ t, f (π t * k) ∂τ)
    (ψ : G → ℝ≥0) (hψ : Continuous ψ) (heq : ∀ t g, (ψ (π t * g) : ℝ≥0∞) * d t = ψ g) (g : G) :
    ∫⁻ k, (ψ (k.1 * g) : ℝ≥0∞) ∂κ = ∫⁻ k, (ψ k.1 : ℝ≥0∞) ∂κ := by sorry
