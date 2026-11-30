-- Prove2me | Theorems.hex_50.hex_06.Thm_P2M_GlobalTheory_BoundaryMaps_exists_jac__map_22caa96cafd2
-- name    : P2M_GlobalTheory_BoundaryMaps_exists_jac__map_22caa96cafd2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:19:53.389977+00:00
-- url     : https://prove2.me/theorems/5006cb48-c9cd-55fc-b351-a0227f802333
-- title:
--   P2 M Global Theory Boundary Maps exists jac  map 22caa96cafd2: P2 M Global Theory Boundary Maps exists jac  map 22caa96cafd2
-- statement:
--   The P2 M Global Theory Boundary Maps exists jac  map 22caa96cafd2 construction uses the P2 M Global Theory Boundary Maps exists jac  map 22caa96cafd2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIrreducibleSubquotient.lean#L77-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIrreducibleSubquotient.lean#L77-L108

import Mathlib
import Definitions.hex_4d.hex_2c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_BoundaryVanishingPullback
import Definitions.hex_25.hex_0e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_OpenClosedSequences
import Definitions.hex_d5.hex_1e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IrreducibleTensorCharacter
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_33.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionContragredient
import Definitions.hex_75.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerEquivUpperSwap
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_a6.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIrreducibleSubquotient
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL
open scoped TensorProduct
open GlobalTheory GlobalTheory.BoundaryMaps
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem P2M_GlobalTheory_BoundaryMaps_exists_jac__map_22caa96cafd2 {a b n : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype n] [DecidableEq n] (e : a ⊕ b ≃ n) (e' : b ⊕ a ≃ n) {R : Representation ℂ (GL a k) W}
    (hR : IsSmooth R) {χ : kˣ →* ℂˣ} (hχ : IsSmoothChar χ) {π : Representation ℂ (GL n k) V}
    (hπ : IsSmooth π) (f : (ind₂Lower e (extTensor R (detRep b χ))).IntertwiningMap (contra π))
    (hf : f.toLinearMap ≠ 0) :
    ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y) (σ : Representation ℂ (Levi k (Two b a)) Y)
      (φ : (jac (two e') π).IntertwiningMap σ), φ.toLinearMap ≠ 0 ∧
        ∀ g : Levi k (Two b a), g true = 1 → ∀ y, σ g y = (detChar b χ⁻¹ (g false) : ℂ) • y := by sorry

alias «GlobalTheory».«BoundaryMaps».«exists_jac₂_map» := P2M_GlobalTheory_BoundaryMaps_exists_jac__map_22caa96cafd2
