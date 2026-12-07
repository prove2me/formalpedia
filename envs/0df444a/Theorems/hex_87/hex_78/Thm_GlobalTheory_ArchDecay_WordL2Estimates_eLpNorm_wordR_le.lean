-- Prove2me | Theorems.hex_87.hex_78.Thm_GlobalTheory_ArchDecay_WordL2Estimates_eLpNorm_wordR_le
-- name    : GlobalTheory.ArchDecay.WordL2Estimates.eLpNorm_wordR_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:57:47.022169+00:00
-- url     : https://prove2.me/theorems/8778462d-c231-52d6-bb75-e3c0a4353dc5
-- title:
--   Word L2 Estimates: e Lp Norm word R le
-- statement:
--   The Word L2 Estimates construction uses the e Lp Norm word R le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WordOperatorL2BoundPolynomial.lean#L168-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WordOperatorL2BoundPolynomial.lean#L168-L218

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_86.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordAppend
import Definitions.hex_9d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppSmul
import Definitions.hex_4e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanDecayOperatorApplyMemAdelicSchwartz
import Definitions.hex_33.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzMemL2
import Definitions.hex_e1.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordOperatorL2BoundPolynomial
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open scoped Classical
open GlobalTheory.ArchDecay
noncomputable section
open GlobalTheory GlobalTheory.ArchDecay GlobalTheory.ArchDecay.WordL2Estimates
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
variable (T : (κ → mixedEmbedding.mixedSpace F) →L[ℝ] ((κ → mixedEmbedding.mixedSpace F) →L[ℝ] ℝ)) (c : ℂ)

theorem GlobalTheory.ArchDecay.WordL2Estimates.eLpNorm_wordR_le (μ : @Measure (κ → AF F) (borel _)) (hμ : @Measure.IsAddHaarMeasure _ _ _ (borel _) μ)
    (P : ℕ) : ∀ Φ ∈ schA F κ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 1 ≤ ρ → ∀ zs : List (Dir F κ), zs.length ≤ P →
      (∀ ζ ∈ zs, ‖ζ‖ ≤ ρ) → eLpNorm (wordR F T c zs Φ) 2 μ ≤ ENNReal.ofReal (C * ρ ^ P) := by sorry
