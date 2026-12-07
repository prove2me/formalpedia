-- Prove2me | Theorems.hex_4e.hex_d0.Thm_GlobalTheory_ThetaConeSwap_tsum_enorm_le
-- name    : GlobalTheory.ThetaConeSwap.tsum_enorm_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:30:30.998141+00:00
-- url     : https://prove2.me/theorems/4ed0e2fb-fac7-52ae-8700-4ff9dac824f0
-- title:
--   Theta Cone Swap: tsum enorm le
-- statement:
--   The Theta Cone Swap construction uses the tsum enorm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBStabilizerIntegralFinite.lean#L268-L347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBStabilizerIntegralFinite.lean#L268-L347

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_2c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaGlobal
import Definitions.hex_35.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaReal
import Definitions.hex_09.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaFinite
import Definitions.hex_9b.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralIdeleMajorantFinite
import Definitions.hex_6c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEigenIntertwinerTripleCompatible
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_54.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIntegralFinite
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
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
open GlobalTheory GlobalTheory.ThetaConeSwap
open GlobalTheory.HeisSchA GlobalTheory.Published.Metaplectic GlobalTheory.DiffDecay GlobalTheory.XTermDecay
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
variable {E : Type} [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThetaConeSwap.tsum_enorm_le {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ)
    {χX χW : Chr F E} {om : Rep σ X W} (hom : M.IsWeil ψ χX χW om) {K : Set (UA σ X.J)} (hK : IsCompact K) (h : UA σ W.J)
    {Φ : Fn F n d} (hΦ : Φ ∈ schA F (Fin n × Fin d)) (e : Fn F n d →ₗ[ℂ] (κ → AF F) → ℂ)
    (hmaps : ∀ Ψ ∈ schA F _, e Ψ ∈ schA F κ) (hadm : ∀ l ∈ (adeleClass F).adm κ, l ∘ₗ e ∈ (adeleClass F).adm _)
    {ι : Type} [Fintype ι] (S U : ι → Matrix (Fin n) (Fin d) (AE F E))
    (hSU : ∀ i j, symp (R := AF F) (cA σ) (-1) (incM F X.J) (incM F W.J) (S j) (U i) = if i = j then 1 else 0)
    (hinv : ∀ i (a : AF F), ∀ Ψ ∈ schA F _, e (M.co.rho ψ (a • U i) Ψ) = e Ψ) :
    ∃ Ω : Set (ι → Af F), IsCompact Ω ∧ ∀ N : ℕ, ∃ C : ℝ, ∀ k ∈ K, ∀ x : ι → AF F,
      ∑' ξ : κ → F, ‖e (M.co.rho ψ (∑ i, x i • S i) (om (k, h) Φ)) (fun i => algebraMap F (AF F) (ξ i))‖ₑ ≤
        ENNReal.ofReal C * Ω.indicator
          (fun _ => ENNReal.ofReal ((1 + ∑ i, ∑ v : InfinitePlace F, ‖(x i).1 v‖) ^ (-(N : ℝ)))) (fun i => (x i).2) := by sorry
