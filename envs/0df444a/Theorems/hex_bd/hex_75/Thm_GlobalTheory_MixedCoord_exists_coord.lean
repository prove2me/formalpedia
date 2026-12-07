-- Prove2me | Theorems.hex_bd.hex_75.Thm_GlobalTheory_MixedCoord_exists_coord
-- name    : GlobalTheory.MixedCoord.exists_coord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:22:57.890268+00:00
-- url     : https://prove2.me/theorems/bd7569a5-8d56-50a2-9990-2ad50f1dc2df
-- title:
--   Mixed Coord: exists coord
-- statement:
--   The Mixed Coord construction uses the exists coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairRestrictionAdapted.lean#L50-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairRestrictionAdapted.lean#L50-L225

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagInt
import Definitions.hex_ac.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzNe
import Definitions.hex_a2.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairRestrictionAdapted
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_48.hex_9f.Thm_GlobalTheory_DualPairCompare_exists_coord
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_HermGlobal_exists_coord
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_be.hex_bc.Thm_GlobalTheory_SelfDualGenus_exists_coord
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue
import Theorems.hex_7a.hex_08.Thm_GlobalTheory_SplitCoord_exists_coord
import Theorems.hex_cc.hex_da.Thm_GlobalTheory_SplitOffPlaces_exists_coord
import Theorems.hex_6d.hex_b1.Thm_GlobalTheory_VacuumLine_exists_coord
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue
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
open GlobalTheory GlobalTheory.MixedCoord
open GlobalTheory.ThK.Adapt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
set_option maxHeartbeats 800000

theorem GlobalTheory.MixedCoord.exists_coord : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d)
    (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ), IsPair B M χX χW om r s r' s' →
    ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ : ℕ) (M₁ : Model σ X W₁) (om₁ : Rep σ X W₁) (r₁ s₁ : ℕ),
      H'.IsAdapted σ B W W₁ i₀ i₁ → IsPair B M₁ χX χW om₁ r s r₁ s₁ →
      ∀ (dd₁ : Darboux (symp (cA σ) (-1) (incM F W₁.J) (dbl (incM F X.J))) ((Fin n × Fin d₁) ⊕ (Fin n × Fin d₁))),
        (∀ x : Matrix (Fin d₁) (Fin n ⊕ Fin n) E, ∃ u v : (Fin n × Fin d₁) ⊕ (Fin n × Fin d₁) → F,
          dd₁.e (incM F x) = (fun i => algebraMap F (AF F) (u i), fun i => algebraMap F (AF F) (v i))) →
      ∃ (κa : Type) (_ : Fintype κa) (ε : (Fin n × Fin d) ⊕ (Fin n × Fin d) ≃ κa ⊕ ((Fin n × Fin d₁) ⊕ (Fin n × Fin d₁)))
        (C : Matrix κa (Fin n) E)
        (dN : Darboux (symp (cA σ) (-1) (incM F W.J) (dbl (incM F X.J))) ((Fin n × Fin d) ⊕ (Fin n × Fin d))),
        (∀ x : Matrix (Fin d) (Fin n ⊕ Fin n) E, ∃ u v : (Fin n × Fin d) ⊕ (Fin n × Fin d) → F,
          dN.e (incM F x) = (fun i => algebraMap F (AF F) (u i), fun i => algebraMap F (AF F) (v i))) ∧
        (∀ z : Fin n → E, (∀ k, ∑ j, Algebra.trace F E (C k j * z j) = 0) → z = 0) ∧
        (∀ z : Matrix (Fin d₁) (Fin n ⊕ Fin n) (AE F E),
          dN.e (incM F H'.ι * z) = (GlobalTheory.ThK.Adapt.glue ε 0 (dd₁.e z).1, GlobalTheory.ThK.Adapt.glue ε 0 (dd₁.e z).2)) ∧
        (∀ y : Fin n ⊕ Fin n → AE F E, ∃ q : κa → AF F,
          dN.e (Matrix.vecMulVec (incV F H'.x) y) = (0, GlobalTheory.ThK.Adapt.glue ε q 0)) ∧
        (∀ y : Fin n → AE F E, dN.e (Matrix.vecMulVec (incV F H'.y) (Sum.elim y y)) =
          (GlobalTheory.ThK.Adapt.glue ε (fun k => ∑ j, Algebra.trace (AF F) (AE F E) (inclR (F := F) (AF F) (C k j) * y j)) 0, 0)) := by sorry
