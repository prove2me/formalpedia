-- Prove2me | Theorems.hex_c8.hex_d3.Thm_GlobalTheory_Published_HoweDualityFiniteModel_unitary_rank_zero
-- name    : GlobalTheory.Published.HoweDualityFiniteModel.unitary_rank_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:52:47.542781+00:00
-- url     : https://prove2.me/theorems/c8d347ac-7dfa-5cc0-a9c5-36cbfb180c24
-- title:
--   Howe Duality Finite Model: unitary rank zero
-- statement:
--   The Howe Duality Finite Model construction uses the unitary rank zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ConclusionRankZero.lean#L202-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ConclusionRankZero.lean#L202-L218

import Mathlib
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
import Definitions.hex_87.hex_51.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ConclRankZeroRight
import Definitions.hex_2d.hex_24.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConclusionRankZero_719714706465a47c
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.HoweDualityFiniteModel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
  {X : Spc F E n} {W : Spc F E d}
open scoped TensorProduct
variable {G H Y V T : Type} [Group G] [Group H] [TopologicalSpace Y] [AddCommGroup V] [Module ℂ V] [AddCommGroup T]
  [Module ℂ T]

theorem GlobalTheory.Published.HoweDualityFiniteModel.unitary_rank_zero (K : Type) [Field K] [CharZero K] [Invertible (2 : K)] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (e : K) [Fact (∀ r : K, r ^ 2 ≠ e + 0 * r)] :
    ∃ (_ : TopologicalSpace (QuadraticAlgebra K e 0)) (_ : IsModuleTopology K (QuadraticAlgebra K e 0))
      (c : QuadraticAlgebra K e 0 →ₐ[K] QuadraticAlgebra K e 0) (δ : QuadraticAlgebra K e 0) (ψ : AddChar K ℂ)
      (JA : Matrix (Fin 0) (Fin 0) (QuadraticAlgebra K e 0)) (JB : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra K e 0))
      (co : Darboux (symp c 1 JA JB) Empty) (om : UG c JA × UG c JB →* Module.End ℂ ((Empty → K) → ℂ)),
      IsQuad c δ ∧ Continuous ψ ∧ (∀ t, ‖ψ t‖ = 1) ∧ ψ ≠ 1 ∧ IsHerm c JA ∧ (∀ i j, c (1 * JB j i) = -(1 * JB i j)) ∧
      JB.det ≠ 0 ∧ ResEtaPow (R := K) ⊥ (1 : (QuadraticAlgebra K e 0)ˣ →* Circle) 0 ∧
      ResEtaPow (R := K) ⊥ (1 : (QuadraticAlgebra K e 0)ˣ →* Circle) 2 ∧ IsUWeilPair c (sbClass K) ψ 1 JA JB co 1 1 om ∧
      HoweDualityFor om ∧ HoweDualityFor (om.comp (MulEquiv.prodComm (M := UG c JB) (N := UG c JA)).toMonoidHom) := by sorry
