-- Prove2me | Theorems.hex_79.hex_04.Thm_GlobalTheory_ChowHt_Associativity_hilbertDegree_sup_eq_sum
-- name    : GlobalTheory.ChowHt.Associativity.hilbertDegree_sup_eq_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:50:36.494688+00:00
-- url     : https://prove2.me/theorems/790407d5-72ef-5d72-9f8f-89b553195d06
-- title:
--   Associativity: hilbert Degree sup eq sum
-- statement:
--   The Associativity construction uses the hilbert Degree sup eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertDegreeEqSumOverComponents.lean#L249-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertDegreeEqSumOverComponents.lean#L249-L338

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

theorem GlobalTheory.ChowHt.Associativity.hilbertDegree_sup_eq_sum :
    ∀ {k : Type} [Field k] {N e : ℕ} {P : Ideal (MvPolynomial (Fin N) k)},
    P.IsHomogeneous (homogeneousSubmodule (Fin N) k) → P.IsPrime →
    ringKrullDim (MvPolynomial (Fin N) k ⧸ P) = (e + 1 + 1 : ℕ) →
    ∀ {u : Fin N → k}, hyperplaneForm u ∉ P →
    GlobalTheory.hilbertDegree (P ⊔ Ideal.span {hyperplaneForm u}) =
      (hyperplaneSection P u).sum (fun Q m => m * GlobalTheory.hilbertDegree Q) := by sorry
