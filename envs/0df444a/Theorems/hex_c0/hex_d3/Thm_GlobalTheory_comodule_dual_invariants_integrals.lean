-- Prove2me | Theorems.hex_c0.hex_d3.Thm_GlobalTheory_comodule_dual_invariants_integrals
-- name    : GlobalTheory.comodule_dual_invariants_integrals
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:44:32.89449+00:00
-- url     : https://prove2.me/theorems/c0d3f3cb-5ce1-4b04-b205-cdcd57ecbbb6
-- title:
--   Global Theory: comodule dual invariants integrals
-- statement:
--   The Global Theory construction uses the comodule dual invariants integrals property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L647-L689
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L647-L689

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv
open GlobalTheory
universe u v w

theorem GlobalTheory.comodule_dual_invariants_integrals (R : Type u) [CommRing R] :
    (∀ (H : Type v) [Semiring H] [Bialgebra R H] [Module.Finite R H] [Module.Projective R H]
      (M : Type w) [AddCommGroup M] [Module R M],
      (∃ e : {ρ : M →ₗ[R] M ⊗[R] H // IsCoaction ρ} ≃ (CartierDual R H →ₐ[R] Module.End R M),
        ∀ ρ w m, e ρ w m = TensorProduct.rid R M (w.ofConv.lTensor M (ρ.1 m))) ∧
      (∀ (ρ : M →ₗ[R] M ⊗[R] H) (h : IsCoaction ρ) (m : M),
        (∀ w, h.dualAction w m = TensorProduct.rid R M (w.ofConv.lTensor M (ρ m))) ∧
        (ρ m = m ⊗ₜ 1 ↔ ∀ w : CartierDual R H, h.dualAction w m = w 1 • m) ∧
        ∀ Λ : CartierDual R H, (∀ w : CartierDual R H, w 1 = 0 → w * Λ = 0) →
          ρ (h.dualAction Λ m) = h.dualAction Λ m ⊗ₜ 1)) ∧
    (∀ (D : Type v) [CommRing D] [Algebra R D] (ε : D →ₐ[R] R),
      (∀ Λ, Λ ∈ (RingHom.ker ε).annihilator ↔ ∀ w, w * Λ = ε w • Λ) ∧
      (∀ (M : Type w) [AddCommGroup M] [Module R M] [Module D M] [IsScalarTower R D M],
        ∀ Λ ∈ (RingHom.ker ε).annihilator, ∀ (m : M) (w : D), w • Λ • m = ε w • Λ • m) ∧
      ∀ (K : Type w) [Field K] [Algebra R K] [Algebra.Etale K (K ⊗[R] D)],
        ∃ e : K ⊗[R] D, IsIdempotentElem e ∧ augmentationBaseChange K ε e = 1 ∧
          Function.Bijective
            ((augmentationBaseChange K ε).prod (Ideal.Quotient.mkₐ K (Ideal.span {e}))) ∧
          RingHom.ker (augmentationBaseChange K ε) = Ideal.span {1 - e} ∧
          (RingHom.ker (augmentationBaseChange K ε)).annihilator.restrictScalars K = K ∙ e ∧
          Module.finrank K
            ((RingHom.ker (augmentationBaseChange K ε)).annihilator.restrictScalars K) = 1 ∧
          ∀ Λ ∈ (RingHom.ker ε).annihilator, (1 : K) ⊗ₜ[R] Λ = algebraMap R K (ε Λ) • e) ∧
    (∀ (σ : Type v) [Fintype σ] [DecidableEq σ] (a : Matrix σ σ (MvPowerSeries σ R))
      (f : σ → MvPowerSeries σ R), (∀ i, f i = ∑ j, a i j * MvPowerSeries.X j) →
      ∃ ε : (MvPowerSeries σ R ⧸ Ideal.span (Set.range f)) →ₐ[R] R,
        (∀ g, ε (Ideal.Quotient.mk _ g) = MvPowerSeries.constantCoeff g) ∧
        (∀ j, Ideal.Quotient.mk (Ideal.span (Set.range f)) a.det *
          Ideal.Quotient.mk _ (MvPowerSeries.X j) = 0) ∧
        Ideal.Quotient.mk _ a.det ∈ (RingHom.ker ε).annihilator ∧
        ε (Ideal.Quotient.mk _ a.det) = (a.map MvPowerSeries.constantCoeff).det) := by sorry
