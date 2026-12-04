-- Prove2me | Theorems.hex_99.hex_32.Thm_GlobalTheory_HeightShift_isImageHeight_shift
-- name    : GlobalTheory.HeightShift.isImageHeight_shift
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:37:20.217454+00:00
-- url     : https://prove2.me/theorems/993221f4-ad84-58fd-ac20-2bf516f07581
-- title:
--   Height Shift: is Image Height shift
-- statement:
--   The Height Shift construction uses the is Image Height shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormHeightExpSmul.lean#L76-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormHeightExpSmul.lean#L76-L93

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_c1.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormHeightExpSmul
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField Module GlobalTheory.ChowHt GlobalTheory.CompHt MeasureTheory ReciprocityTheory.MultiplicativeHeights
open GlobalTheory GlobalTheory.HeightShift

theorem GlobalTheory.HeightShift.isImageHeight_shift : ∀ (K V Ω : Type) [Field K] [NumberField K] [AddCommGroup V] [Module K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Field Ω] [Algebra K Ω] (Nm : (K →+* ℂ) → V → ℝ)
    (L : Submodule (𝓞 K) V) (ev : V →ₗ[K] Ω) (D : ℕ) (h : ℝ), ∀ t : (K →+* ℂ) → ℝ,
    (∀ σ, t ((starRingEnd ℂ).comp σ) = t σ) → IsImageHeight Nm L ev D h →
    IsImageHeight (fun σ x => Real.exp (-t σ) * Nm σ x) L ev D (h + (∑ σ, t σ) / (finrank ℚ K : ℝ)) := by sorry
