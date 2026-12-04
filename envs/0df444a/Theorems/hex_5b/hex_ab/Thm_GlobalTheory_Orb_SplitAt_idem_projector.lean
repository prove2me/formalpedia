-- Prove2me | Theorems.hex_5b.hex_ab.Thm_GlobalTheory_Orb_SplitAt_idem_projector
-- name    : GlobalTheory.Orb.SplitAt.idem_projector
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:18:06.217535+00:00
-- url     : https://prove2.me/theorems/5babb16c-9258-5ec1-ad29-c36e51f3653b
-- title:
--   Split At: idem projector
-- statement:
--   The Split At construction uses the idem projector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralMulRightOfCompact.lean#L399-L418
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralMulRightOfCompact.lean#L399-L418

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_d3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemCharIdem
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_60.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralMulRightOfCompact
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.SplitWeil GlobalTheory.PRep GlobalTheory.LocGL
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Orb
open GlobalTheory.Orb.SplitAt
open NumberField IsDedekindDomain GlobalTheory.AdelicU Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {L : Submodule (𝓞 E) (Fin n → E)} [Submodule.IsLattice E L]
  {v : HeightOneSpectrum (𝓞 F)} (s : SplitAt σ J L v)

theorem GlobalTheory.Orb.SplitAt.idem_projector (μ : Measure (GLoc σ J v)) [μ.IsHaarMeasure] {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {τ : Representation ℂ (GL (Fin n) (ResF v)) W} (hτ : τ.IsIrreducible) :
    conv μ (s.idem μ τ) (s.idem μ τ) = s.idem μ τ ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GLoc σ J v) V), IsSmooth ρ →
      (∀ k : stabLoc σ J L v, smoothOp ρ μ (s.idem μ τ) ∘ₗ ρ k = ρ k ∘ₗ smoothOp ρ μ (s.idem μ τ)) ∧
      smoothOp ρ μ (s.idem μ τ) ∘ₗ smoothOp ρ μ (s.idem μ τ) = smoothOp ρ μ (s.idem μ τ) ∧
      LinearMap.range (smoothOp ρ μ (s.idem μ τ)) =
        (isotypic (ρ.comp (stabLoc σ J L v).subtype) (τ.comp s.red)).toSubmodule ∧
      (smoothOp ρ μ (s.idem μ τ) ≠ 0 ↔
        ∃ f : Representation.IntertwiningMap (τ.comp s.red) (ρ.comp (stabLoc σ J L v).subtype), f ≠ 0)) ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : (GLoc σ J v) →* (H →L[ℂ] H)),
      IsUnitaryRep π →
      (∀ k : stabLoc σ J L v, repOp π μ (s.idem μ τ) ∘L π k = π k ∘L repOp π μ (s.idem μ τ)) ∧
      repOp π μ (s.idem μ τ) ∘L repOp π μ (s.idem μ τ) = repOp π μ (s.idem μ τ) ∧
      IsSelfAdjoint (repOp π μ (s.idem μ τ)) ∧
      LinearMap.range (repOp π μ (s.idem μ τ)).toLinearMap =
        (isotypic ((linRep π).comp (stabLoc σ J L v).subtype) (τ.comp s.red)).toSubmodule ∧
      (repOp π μ (s.idem μ τ) ≠ 0 ↔
        ∃ f : Representation.IntertwiningMap (τ.comp s.red) ((linRep π).comp (stabLoc σ J L v).subtype), f ≠ 0) := by sorry
