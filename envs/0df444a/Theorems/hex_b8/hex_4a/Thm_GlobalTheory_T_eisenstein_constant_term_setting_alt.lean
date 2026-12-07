-- Prove2me | Theorems.hex_b8.hex_4a.Thm_GlobalTheory_T_eisenstein_constant_term_setting_alt
-- name    : GlobalTheory.T.eisenstein_constant_term_setting_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:43:20.983806+00:00
-- url     : https://prove2.me/theorems/b84a37c9-d4a2-55cd-9415-0a16688d3be6
-- title:
--   T: eisenstein constant term setting alt
-- statement:
--   The T construction uses the eisenstein constant term setting alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinConstantTermSettingAltBis.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinConstantTermSettingAltBis.lean#L13-L24

import Mathlib
import Definitions.hex_7c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoleResOfPrint
import Mathlib
import Definitions.hex_86.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinResidueLine_af037336095268b2
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_d1.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinConstantTermSettingAltBis
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eisenstein_constant_term_setting_alt : GlobalTheory.Published.EisensteinResidueLine → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E) (L : Submodule (𝓞 E) (Fin n → E))
    (a : GL (Fin n) (AF F ⊗[F] E)) (h : GAd σ J → ℝ) (Eis : ℂ → GAd σ J → ℂ) (c : ℂ → ℂ),
    HidaSetting σ J X Y L a h → EisensteinHyp σ J (col0 X) (col0 Y) h Eis c → ∀ mid : ℂ → GAd σ J → ℂ, (∀ g, DifferentiableOn ℂ (mid · g) {s : ℂ | ((n : ℝ) - 1) / 2 - 1 < s.re}) → (∀ (μ : Measure (unipRad σ J (col0 X))) (𝓕 : Set (unipRad σ J (col0 X))), μ.IsHaarMeasure →
      IsFundamentalDomain ((ratPts σ J).subgroupOf (unipRad σ J (col0 X))) 𝓕 μ → μ 𝓕 = 1 →
      ∀ s : ℂ, ((n : ℝ) - 1) / 2 < s.re → ∀ g, ∫ u in 𝓕, Eis s (u.1 * g) ∂μ =
        (h g : ℂ) ^ (s + (((n : ℂ) - 1) / 2)) + mid s g + c s * (h g : ℂ) ^ (-s + (((n : ℂ) - 1) / 2))) →
      ∃ (u : ℂ → ℂ) (U₀ U : Set ℂ) (Hol : ℂ → GAd σ J → ℂ) (C : ℝ) (N : ℕ),
        (U₀ ∈ 𝓝 (((n : ℂ) - 1) / 2) ∧ DifferentiableOn ℂ u U₀ ∧ u (((n : ℂ) - 1) / 2) ≠ 0 ∧ ∀ s ∈ U₀, s ≠ (((n : ℂ) - 1) / 2) → c s = u s / (s - (((n : ℂ) - 1) / 2))) ∧ U ∈ 𝓝 (((n : ℂ) - 1) / 2) ∧
        (∀ s ∈ U, s ≠ (((n : ℂ) - 1) / 2) → ∀ g, Hol s g = (s - (((n : ℂ) - 1) / 2)) * Eis s g) ∧ (∀ g, DifferentiableOn ℂ (Hol · g) U) ∧
        (∀ s ∈ U, ∀ g, ‖Hol s g‖ ≤ C * (height σ J g : ℝ) ^ N) ∧ ∀ g, Hol (((n : ℂ) - 1) / 2) g = u (((n : ℂ) - 1) / 2) := by sorry
