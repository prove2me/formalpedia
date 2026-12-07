-- Prove2me | Theorems.hex_a7.hex_91.Thm_GlobalTheory_UnipCTLevi_setIntegral_comp_aut
-- name    : GlobalTheory.UnipCTLevi.setIntegral_comp_aut
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:20:46.342679+00:00
-- url     : https://prove2.me/theorems/a79171d8-1c01-57ae-bbd2-0203e3256c4f
-- title:
--   Unip CTLevi: set Integral comp aut
-- statement:
--   The Unip CTLevi construction uses the set Integral comp aut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicUnfoldingRationalLevi.lean#L14-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicUnfoldingRationalLevi.lean#L14-L37

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_6d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicUnfoldingRationalLevi
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnipCTLevi
open GlobalTheory.UnipCT

theorem GlobalTheory.UnipCTLevi.setIntegral_comp_aut {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [LocallyCompactSpace N]
    [SecondCountableTopology N] [T2Space N] [MeasurableSpace N] [BorelSpace N] (Γ : Subgroup N) [Countable Γ]
    (φ : N ≃* N) (c1 : Continuous φ) (c2 : Continuous φ.symm) (hφ : ∀ u, φ u ∈ Γ ↔ u ∈ Γ)
    (g : N → ℂ) (hg : ∀ γ ∈ Γ, ∀ x, g (γ * x) = g x)
    (μ : Measure N) [μ.IsHaarMeasure] (𝓕 : Set N) (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) (h1 : μ 𝓕 = 1) :
    ∫ x in 𝓕, g (φ x) ∂μ = ∫ x in 𝓕, g x ∂μ := by sorry
