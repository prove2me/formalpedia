-- Prove2me | Theorems.hex_a8.hex_30.Thm_GlobalTheory_ResidueEisenstein_measure_shell_le
-- name    : GlobalTheory.ResidueEisenstein.measure_shell_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:01:07.744639+00:00
-- url     : https://prove2.me/theorems/a830bef7-3514-589c-93c4-09a8f95833f2
-- title:
--   Residue Eisenstein: measure shell le
-- statement:
--   The Residue Eisenstein construction uses the measure shell le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasureHeightShellLeIsotropicFrameQuotient.lean#L17-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasureHeightShellLeIsotropicFrameQuotient.lean#L17-L52

import Mathlib
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_95.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureTranslateShellLeDivModulus
import Definitions.hex_e7.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameUnipotentRadicalClosedFundDomainMassOne
import Definitions.hex_a1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactLevelHeightScalesIsotropicFrameStatement
import Definitions.hex_2e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviCentreFlowWittFrameStatement
import Definitions.hex_53.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviCentreFlowConjScalesHaarIsotropicUnipotentStatement
import Definitions.hex_73.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalIsotropicStabiliserSplitLatticeStatement
import Definitions.hex_f9.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightSlabSubsetUnipotentLeviCompactStatement
import Definitions.hex_e0.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureHeightShellLeIsotropicFrameQuotient
import Theorems.hex_64.hex_dd.Thm_GlobalTheory_FlatNorm_Generates_restrict
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ResidueEisenstein

theorem GlobalTheory.ResidueEisenstein.measure_shell_le : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E) (L : Submodule (𝓞 E) (Fin n → E)) (a : GL (Fin n) (AF F ⊗[F] E)) (h : GAd σ J → ℝ), DataJ σ J X Y L a h → ∀ (μ : Measure (GAd σ J)) (D : Set (GAd σ J)), μ.IsHaarMeasure → IsFundamentalDomain ((ratPts σ J ⊓ GlobalTheory.StdPar.frameStab σ J X ⊤) : Subgroup (GAd σ J)) D μ → ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ j : ℕ, μ.restrict D {x | Real.exp (-(j + 1 : ℝ)) < h x ∧ h x ≤ Real.exp (-(j : ℝ))} ≤ B * ENNReal.ofReal (Real.exp (((n : ℝ) - (r + 1)) * j)) := by sorry
