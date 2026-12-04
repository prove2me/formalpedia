-- Prove2me | Theorems.hex_4f.hex_08.Thm_GlobalTheory_Orb_smoothOp_typeIdem
-- name    : GlobalTheory.Orb.smoothOp_typeIdem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:21:00.481577+00:00
-- url     : https://prove2.me/theorems/4f08ec8c-2362-5057-a96f-43c05d98e90b
-- title:
--   Orb: smooth Op type Idem
-- statement:
--   The Orb construction uses the smooth Op type Idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralMulRightOfCompact.lean#L303-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralMulRightOfCompact.lean#L303-L314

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

theorem GlobalTheory.Orb.smoothOp_typeIdem [T2Space G] [Finite Q] (hτ : τ.IsIrreducible) {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (hρ : IsSmooth ρ) :
    (∀ k : K, smoothOp ρ μ (typeIdem μ r τ) ∘ₗ ρ k = ρ k ∘ₗ smoothOp ρ μ (typeIdem μ r τ)) ∧
      smoothOp ρ μ (typeIdem μ r τ) ∘ₗ smoothOp ρ μ (typeIdem μ r τ) = smoothOp ρ μ (typeIdem μ r τ) ∧
      LinearMap.range (smoothOp ρ μ (typeIdem μ r τ)) = (isotypic (ρ.comp K.subtype) (τ.comp r)).toSubmodule ∧
      (smoothOp ρ μ (typeIdem μ r τ) ≠ 0 ↔
        ∃ f : Representation.IntertwiningMap (τ.comp r) (ρ.comp K.subtype), f ≠ 0) := by sorry
