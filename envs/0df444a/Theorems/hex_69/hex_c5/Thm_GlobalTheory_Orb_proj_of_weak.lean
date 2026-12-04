-- Prove2me | Theorems.hex_69.hex_c5.Thm_GlobalTheory_Orb_proj_of_weak
-- name    : GlobalTheory.Orb.proj_of_weak
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:57:02.510762+00:00
-- url     : https://prove2.me/theorems/69c591b9-6863-5bdc-bbe0-c6bb39ab6a0e
-- title:
--   Orb: proj of weak
-- statement:
--   The Orb construction uses the proj of weak property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralMulRightOfCompact.lean#L243-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralMulRightOfCompact.lean#L243-L299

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
variable {G Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [Group Q] (μ : Measure G) [μ.IsHaarMeasure] {K : Subgroup G} (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
  {F : G → ℂ}
include ho hc
variable {r : K →* Q} (hr : Function.Surjective r) (hk : IsOpen (r.ker : Set K))
variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (τ : Representation ℂ Q W)
include hr hk

theorem GlobalTheory.Orb.proj_of_weak [Finite Q] (hτ : τ.IsIrreducible) {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {L : Set (V →ₗ[ℂ] ℂ)} (hsep : ∀ v w, (∀ l ∈ L, l v = l w) → v = w)
    (hst : ∀ l ∈ L, ∀ g, l ∘ₗ ρ g ∈ L) (hct : ∀ l ∈ L, ∀ v, Continuous fun g => l (ρ g v)) {B P : V →ₗ[ℂ] V}
    (hB : ∀ l ∈ L, ∀ v, l (B v) = ∫ g, (kerSet r).indicator (1 : G → ℂ) g * l (ρ g v) ∂μ)
    (hP : ∀ l ∈ L, ∀ v, l (P v) = ∫ g, typeIdem μ r τ g * l (ρ g v) ∂μ) :
    (∀ k : K, P ∘ₗ ρ k = ρ k ∘ₗ P) ∧ P ∘ₗ P = P ∧
      LinearMap.range P = (isotypic (ρ.comp K.subtype) (τ.comp r)).toSubmodule ∧
      (P ≠ 0 ↔ ∃ f : Representation.IntertwiningMap (τ.comp r) (ρ.comp K.subtype), f ≠ 0) := by sorry
