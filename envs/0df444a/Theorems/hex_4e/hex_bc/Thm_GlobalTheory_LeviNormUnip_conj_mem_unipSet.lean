-- Prove2me | Theorems.hex_4e.hex_bc.Thm_GlobalTheory_LeviNormUnip_conj_mem_unipSet
-- name    : GlobalTheory.LeviNormUnip.conj_mem_unipSet
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T23:04:44.917125+00:00
-- url     : https://prove2.me/theorems/4ebc87bd-55b1-59fd-a5b8-4aea77c8f0af
-- title:
--   Levi Norm Unip: conj mem unip Set
-- statement:
--   The Levi Norm Unip construction uses the conj mem unip Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviNormalizesUnipotentRadical.lean#L20-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviNormalizesUnipotentRadical.lean#L20-L36

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_92.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemImLine
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinatesInverse
import Definitions.hex_75.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviNormalizesUnipotentRadical
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviNormUnip
open GlobalTheory.ThK.UnipDom.Inverse
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LeviNormUnip.conj_mem_unipSet {σ : E →ₐ[F] E} {d d₁ : ℕ} {J : Matrix (Fin d) (Fin d) E} {H' : Plane E d d₁}
    (g : UA σ J) (c c' : AE F E) (M M' : Matrix (Fin d₁) (Fin d₁) (AE F E))
    (hx : mat g *ᵥ incV F H'.x = c • incV F H'.x) (hx' : mat g⁻¹ *ᵥ incV F H'.x = c' • incV F H'.x) (hcc : c' * c = 1)
    (hι : mat g * incM F H'.ι = incM F H'.ι * M) (hι' : mat g⁻¹ * incM F H'.ι = incM F H'.ι * M') (hMM : M * M' = 1)
    (u : UA σ J) (hu : u ∈ unipSet σ J H') : g * u * g⁻¹ ∈ unipSet σ J H' := by sorry
