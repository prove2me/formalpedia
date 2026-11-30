-- Prove2me | Theorems.hex_ca.hex_a3.Thm_GlobalTheory_PowAut_exists_coprime_lift
-- name    : GlobalTheory.PowAut.exists_coprime_lift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:21:04.463826+00:00
-- url     : https://prove2.me/theorems/caa341f5-11ac-5f46-a25d-ff4d991a3382
-- title:
--   Pow Aut: exists coprime lift
-- statement:
--   The Pow Aut construction uses the exists coprime lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOrderPreservingPowerHomAlgClosurePrimeFiel.lean#L7-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOrderPreservingPowerHomAlgClosurePrimeFiel.lean#L7-L17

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

theorem GlobalTheory.PowAut.exists_coprime_lift (N k a : ℕ) (hN : 0 < N) (hk : 0 < k) (ha : a.Coprime N) :
    ∃ b : ℕ, b.Coprime (N * k) ∧ b ≡ a [MOD N] := by sorry
