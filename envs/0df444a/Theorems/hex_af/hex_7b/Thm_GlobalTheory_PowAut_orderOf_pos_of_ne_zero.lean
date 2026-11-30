-- Prove2me | Theorems.hex_af.hex_7b.Thm_GlobalTheory_PowAut_orderOf_pos_of_ne_zero
-- name    : GlobalTheory.PowAut.orderOf_pos_of_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:22:42.921109+00:00
-- url     : https://prove2.me/theorems/af7b9063-13e4-5d96-9b99-362e9807a3cb
-- title:
--   Pow Aut: order Of pos of ne zero
-- statement:
--   The Pow Aut construction uses the order Of pos of ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOrderPreservingPowerHomAlgClosurePrimeFiel.lean#L43-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOrderPreservingPowerHomAlgClosurePrimeFiel.lean#L43-L56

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

theorem GlobalTheory.PowAut.orderOf_pos_of_ne_zero (g : ℕ) [Fact g.Prime] (x : AlgebraicClosure (ZMod g))
    (hx : x ≠ 0) : 0 < orderOf x := by sorry
