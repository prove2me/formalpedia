-- Prove2me | Theorems.hex_a6.hex_0d.Thm_GlobalTheory_PowAut_exists_powHom
-- name    : GlobalTheory.PowAut.exists_powHom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:22:41.867123+00:00
-- url     : https://prove2.me/theorems/a60d0e19-b27b-57c2-847d-16f154cab489
-- title:
--   Pow Aut: exists pow Hom
-- statement:
--   The Pow Aut construction uses the exists pow Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOrderPreservingPowerHomAlgClosurePrimeFiel.lean#L58-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOrderPreservingPowerHomAlgClosurePrimeFiel.lean#L58-L117

import Mathlib
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_a7.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOrderPreservingPowerHomAlgClosurePrimeFiel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TypeLeaf Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.PowAut

theorem GlobalTheory.PowAut.exists_powHom {K : Type*} [Field K] (hK : ∀ x : K, x ≠ 0 → 0 < orderOf x)
    (M n : ℕ) (hM : 0 < M) (hn : n.Coprime M) :
    ∃ θ : K →* K, Function.Injective θ ∧ (∀ x, orderOf (θ x) = orderOf x) ∧
      ∀ x, x ^ M = 1 → θ x = x ^ n := by sorry
