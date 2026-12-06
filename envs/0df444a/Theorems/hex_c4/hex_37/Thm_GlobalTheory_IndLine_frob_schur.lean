-- Prove2me | Theorems.hex_c4.hex_37.Thm_GlobalTheory_IndLine_frob_schur
-- name    : GlobalTheory.IndLine.frob_schur
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:07:44.323584+00:00
-- url     : https://prove2.me/theorems/c437c904-29b9-5816-a22b-d66237aa134b
-- title:
--   Ind Line: frob schur
-- statement:
--   The Ind Line construction uses the frob schur property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAThetaVanishing.lean#L40-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAThetaVanishing.lean#L40-L147

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_58.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaVanishing
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IndLine
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d n₁ d₁ : ℕ} {Y : Spc F E n} {W : Spc F E d} {Y₁ : Spc F E n₁} {W₁ : Spc F E d₁}

theorem GlobalTheory.IndLine.frob_schur (B : Base F E) (M : Model σ Y W) (M₁ : Model σ Y₁ W₁) (om : Rep σ Y W) (om₁ : Rep σ Y₁ W₁)
    {P P₁ : Type} [AddCommGroup P] [Module ℂ P] [AddCommGroup P₁] [Module ℂ P₁]
    (p : SInf F (Fin n × Fin d) →ₗ[ℂ] P) (p₁ : SInf F (Fin n₁ × Fin d₁) →ₗ[ℂ] P₁) (H' : Plane E d d₁) (χ : Chr F E)
    (z : ℝ) (U : Submodule ℂ P) (hfin : FiniteDimensional ℂ U) (hU : KStabL B M om p W₁ H' U)
    (hirr : ∀ N : Submodule ℂ P, N ≤ U → KStabL B M om p W₁ H' N → N = ⊥ ∨ N = U)
    (honto : (M₁.Pol B.ψ B.emb).map p₁ = ⊤)
    (hA : ∀ k₁ ∈ KInf σ W₁ B.emb, ∃ A : SInf F (Fin n₁ × Fin d₁) →ₗ[ℂ] SInf F (Fin n₁ × Fin d₁),
      ∀ f : SInf F (Fin n₁ × Fin d₁), Acts (evI F) (om₁ (1, k₁)) (⇑f) (⇑(A f)))
    (hmap : ∀ φ φ' : P →ₗ[ℂ] P₁, IsFrobInf B M M₁ om om₁ p p₁ H' χ z φ → IsFrobInf B M M₁ om om₁ p p₁ H' χ z φ' →
      (∃ x ∈ U, φ x ≠ 0) → (∃ x ∈ U, φ' x ≠ 0) → U.map φ = U.map φ')
    (φ φ' : P →ₗ[ℂ] P₁) (hφ : IsFrobInf B M M₁ om om₁ p p₁ H' χ z φ) (hφ' : IsFrobInf B M M₁ om om₁ p p₁ H' χ z φ') :
    (∀ x ∈ U, φ x = 0) ∨ ∃ c : ℂ, ∀ x ∈ U, φ' x = c • φ x := by sorry
