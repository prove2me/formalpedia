-- Prove2me | Theorems.hex_86.hex_be.Thm_GlobalTheory_XiArchDecay_form_decay
-- name    : GlobalTheory.XiArchDecay.form_decay
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:37:22.933308+00:00
-- url     : https://prove2.me/theorems/86beca5b-15d2-53fc-8030-09d7312eaa7b
-- title:
--   Xi Arch Decay: form decay
-- statement:
--   The Xi Arch Decay construction uses the form decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelsAdaptedPlaneEigenMap.lean#L26-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelsAdaptedPlaneEigenMap.lean#L26-L40

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_06.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleMatchedFold
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmittedFormEqAdelicThetaDistribution
import Definitions.hex_f7.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelsAdaptedPlaneEigenMap
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm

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
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.XiArchDecay
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.XiArchDecay.form_decay {κ ι : Type} [Fintype κ] [Fintype ι] (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ)
    (S U : ι → (κ → AF F) × (κ → AF F)) (hSU : ∀ i j, (S j).1 ⬝ᵥ (U i).2 - (U i).1 ⬝ᵥ (S j).2 = if i = j then 1 else 0)
    (l : ((κ → AF F) → ℂ) →ₗ[ℂ] ℂ) (hl : l ∈ (adeleClass F).adm κ)
    (hinv : ∀ i (a : AF F), ∀ Φ ∈ schA F κ, l (schr ψ (a • U i) Φ) = l Φ) (N : ℕ) :
    ∀ Φ ∈ schA F κ, ∃ C : ℝ, ∀ x : ι → AF F, (∀ i, (x i).2 = 0) →
      ‖l (schr ψ (∑ i, x i • S i) Φ)‖ * (1 + ‖fun i => evI F (x i)‖) ^ N ≤ C := by sorry
