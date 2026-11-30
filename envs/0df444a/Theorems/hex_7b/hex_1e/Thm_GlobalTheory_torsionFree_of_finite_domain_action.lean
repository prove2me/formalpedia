-- Prove2me | Theorems.hex_7b.hex_1e.Thm_GlobalTheory_torsionFree_of_finite_domain_action
-- name    : GlobalTheory.torsionFree_of_finite_domain_action
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:42:50.783161+00:00
-- url     : https://prove2.me/theorems/7b1e5259-e03e-57a7-aa3e-d0cab3713fc9
-- title:
--   Global Theory: torsion Free of finite domain action
-- statement:
--   The Global Theory construction uses the torsion Free of finite domain action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaithfulRepMulVecInjective.lean#L7-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaithfulRepMulVecInjective.lean#L7-L25

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_17.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaithfulRepMulVecInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory

theorem GlobalTheory.torsionFree_of_finite_domain_action
    (R Λ : Type) [CommRing R] [IsDomain R] [CommRing Λ] [IsDomain Λ] [Algebra R Λ]
    [Module.Finite R Λ] [FaithfulSMul R Λ] (h : ℕ)
    (ρ : Λ →ₐ[R] Matrix (Fin h) (Fin h) R) (a : Λ) (x : Fin h → R)
    (ha : a ≠ 0) (hx : (ρ a).mulVec x = 0) : x = 0 := by sorry
