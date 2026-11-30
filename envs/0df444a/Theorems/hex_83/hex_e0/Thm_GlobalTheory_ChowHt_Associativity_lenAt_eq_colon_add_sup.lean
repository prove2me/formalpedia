-- Prove2me | Theorems.hex_83.hex_e0.Thm_GlobalTheory_ChowHt_Associativity_lenAt_eq_colon_add_sup
-- name    : GlobalTheory.ChowHt.Associativity.lenAt_eq_colon_add_sup
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:15:16.47882+00:00
-- url     : https://prove2.me/theorems/83e0e22b-f91c-54a9-82c5-280afe0a3a10
-- title:
--   Associativity: len At eq colon add sup
-- statement:
--   The Associativity construction uses the len At eq colon add sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertDegreeEqSumOverComponents.lean#L138-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertDegreeEqSumOverComponents.lean#L138-L146

import Mathlib
import Definitions.hex_bb.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsMultiHomogeneousFixFirstBlock_b3ed944b577456bc
import Definitions.hex_c3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertDegreeEqSumOverComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial GlobalTheory.ChowHt
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.ChowHt.Associativity
variable {R : Type} [CommRing R]

theorem GlobalTheory.ChowHt.Associativity.lenAt_eq_colon_add_sup [IsNoetherianRing R] {J I Q : Ideal R}
    (hQ : Q ∈ J.minimalPrimes) (hJ : J ≤ I) (f : R) :
    lenAt I Q = lenAt (Submodule.colon I {f}) Q + lenAt (I ⊔ Ideal.span {f}) Q := by sorry
