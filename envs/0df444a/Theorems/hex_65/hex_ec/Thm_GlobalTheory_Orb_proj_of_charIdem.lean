-- Prove2me | Theorems.hex_65.hex_ec.Thm_GlobalTheory_Orb_proj_of_charIdem
-- name    : GlobalTheory.Orb.proj_of_charIdem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:20:22.195418+00:00
-- url     : https://prove2.me/theorems/65eca09d-b4e8-5b57-a839-321e89ae8b3b
-- title:
--   Orb: proj of char Idem
-- statement:
--   The Orb construction uses the proj of char Idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralMulRightOfCompact.lean#L42-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralMulRightOfCompact.lean#L42-L76

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_d3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemCharIdem
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_60.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralMulRightOfCompact
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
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
variable {K Q V W : Type} [Group K] [Group Q] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {κ : Representation ℂ K V} {r : K →* Q}

theorem GlobalTheory.Orb.proj_of_charIdem [Fintype Q] [FiniteDimensional ℂ W] (hr : Function.Surjective r)
    {τ : Representation ℂ Q W} (hτ : τ.IsIrreducible) {A P : V →ₗ[ℂ] V} (h1 : ∀ v, A v ∈ fixed κ r.ker)
    (h2 : ∀ v ∈ fixed κ r.ker, A v = v) (h3 : ∀ k v, A (κ k v) = κ k (A v))
    (hP : ∀ v, P v = (charIdem (kerRep κ hr) τ ⟨A v, h1 v⟩ : V)) :
    (∀ k, P ∘ₗ κ k = κ k ∘ₗ P) ∧ P ∘ₗ P = P ∧
      LinearMap.range P = (isotypic κ (τ.comp r)).toSubmodule ∧
      (P ≠ 0 ↔ ∃ f : Representation.IntertwiningMap (τ.comp r) κ, f ≠ 0) := by sorry
