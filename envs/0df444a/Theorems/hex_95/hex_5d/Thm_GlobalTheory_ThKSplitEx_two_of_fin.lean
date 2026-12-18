-- Prove2me | Theorems.hex_95.hex_5d.Thm_GlobalTheory_ThKSplitEx_two_of_fin
-- name    : GlobalTheory.ThKSplitEx.two_of_fin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T00:12:57.718762+00:00
-- url     : https://prove2.me/theorems/955d7ed6-54fb-57c1-99b2-bfc4e074cd22
-- title:
--   Th KSplit Ex: two of fin
-- statement:
--   The Th KSplit Ex construction uses the two of fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleAdaptedPlaneRestriction.lean#L116-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleAdaptedPlaneRestriction.lean#L116-L142

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_fb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementAdaptedStatement
import Definitions.hex_f6.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleAbsGtOneStatement
import Definitions.hex_bc.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralStatement
import Definitions.hex_63.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariantStatement
import Definitions.hex_ae.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermFundamentalDomainStatement
import Definitions.hex_81.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermHaarVanishStatement
import Definitions.hex_9d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedPlaneRestriction
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThKSplitEx
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁}

theorem GlobalTheory.ThKSplitEx.two_of_fin {T M : Type} (L : T → M → Prop) (v : M → ℂ) (χ₁ χ₂ : T → ℂ) {N K : ℕ} (χ : Fin N → T → ℂ)
    (c : Fin N → Fin (K + 1) → ℂ) (lg : T → ℂ)
    (hexp : ∀ t m, L t m → v m = ∑ i, ∑ k, c i k * χ i t * lg t ^ (k : ℕ))
    (htyp : ∀ i k, c i k ≠ 0 → (k : ℕ) = 0 ∧ ((∀ t, χ i t = χ₁ t) ∨ (∀ t, χ i t = χ₂ t))) :
    ∃ A B : ℂ, ∀ t m, L t m → v m = A * χ₁ t + B * χ₂ t := by sorry
