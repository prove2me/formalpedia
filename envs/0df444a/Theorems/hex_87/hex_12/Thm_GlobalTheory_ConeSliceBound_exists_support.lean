-- Prove2me | Theorems.hex_87.hex_12.Thm_GlobalTheory_ConeSliceBound_exists_support
-- name    : GlobalTheory.ConeSliceBound.exists_support
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:30:58.613777+00:00
-- url     : https://prove2.me/theorems/87121574-b25b-5e60-b883-f10938bcd9a1
-- title:
--   Cone Slice Bound: exists support
-- statement:
--   The Cone Slice Bound construction uses the exists support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawEvaluationHaarLocalFactor.lean#L20-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawEvaluationHaarLocalFactor.lean#L20-L56

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_54.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIntegralFinite
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawEvaluationHaarLocalFactor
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
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeSliceBound
open GlobalTheory.HeisSchA GlobalTheory.Published.Metaplectic GlobalTheory.DiffDecay GlobalTheory.XTermDecay
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ConeSliceBound.exists_support {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ)
    {χX χW : Chr F E} {om : Rep σ X W} (hom : M.IsWeil ψ χX χW om) {K : Set (UA σ X.J)} (hK : IsCompact K) (h : UA σ W.J)
    {Φ : Fn F n d} (hΦ : Φ ∈ schA F (Fin n × Fin d)) {V : Type} [AddCommGroup V] [Module ℂ V] (e : Fn F n d →ₗ[ℂ] V)
    {ι : Type} [Fintype ι] (S U : ι → Matrix (Fin n) (Fin d) (AE F E))
    (hSU : ∀ i j, symp (R := AF F) (cA σ) (-1) (incM F X.J) (incM F W.J) (S j) (U i) = if i = j then 1 else 0)
    (hinv : ∀ i (a : AF F), ∀ Ψ ∈ schA F _, e (M.co.rho ψ (a • U i) Ψ) = e Ψ) :
    ∃ Ω : Set (ι → Af F), IsCompact Ω ∧ ∀ k ∈ K, ∀ x : ι → AF F, (fun i => (x i).2) ∉ Ω →
      e (M.co.rho ψ (∑ i, x i • S i) (om (k, h) Φ)) = 0 := by sorry
