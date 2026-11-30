-- Prove2me | Theorems.hex_81.hex_7e.Thm_mme_stothers_phi233_actual_degree_half_margin_extraction
-- name    : mme_stothers_phi233_actual_degree_half_margin_extraction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-09-03T00:31:38.612721+00:00
-- url     : https://prove2.me/theorems/817e3fcb-fd2c-4577-a124-17b7109a19d3
-- title:
--   Actual-degree half-margin extraction for cyclic phi_233
-- statement:
--   Fix a valid cyclic $\phi_{233}$ exact profile and an exact address $a$. Let $D$ be the product of the three ambient fixed-mode star cardinalities at $a$. For a prime $p\ge7$, let $S\subseteq\mathbb F_p$ contain no nonconstant three-term arithmetic progression. If $|S|\ge6D$, then some affine hash state admits a cyclic target subfamily $K$ that is injective in each of its three mode words and whose every coordinatewise-supported triple is diagonal. Moreover,
--
--   $$
--   |K|\ge |\mathcal T|\frac{|S|}{2p^2},
--   $$
--
--   where $\mathcal T$ is the full exact-profile cyclic target family. This is the direct finite extraction statement in terms of the actual integer collision degree, and hence is the form that interfaces without rounding loss with the bounded-degree prime/Behrend construction.
-- source:
--   A. M. Davie and A. J. Stothers, Improved Bound for Complexity of Matrix Multiplication, Proceedings of the Royal Society of Edinburgh A 143(2), 2013, Sections 3 and 5.

import Mathlib.Tactic
import Definitions.hex_5b.hex_ad.Def_mme_stothers_phi233_hash_state_instances
import Theorems.hex_ce.hex_51.Thm_mme_stothers_phi233_hash_state_card
import Theorems.hex_54.hex_1b.Thm_mme_stothers_phi233_uniform_cyclic_mode_degrees
import Theorems.hex_af.hex_2c.Thm_mme_stothers_phi233_named_hash_fiber_package
import Theorems.hex_93.hex_e7.Thm_mme_stothers_phi233_retained_target_ambient_closure
import Theorems.hex_1a.hex_71.Thm_mme_stothers_phi233_cyclic_finset_cardinalities
import Theorems.hex_6e.hex_15.Thm_mme_type2_sharp_retained_cardinality_of_uniform_hash_fibers

open MME BigOperators
open MME.StothersFourth.Phi233

set_option autoImplicit false

theorem mme_stothers_phi233_actual_degree_half_margin_extraction
    {p N alpha beta gamma delta : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (hsum : 2 * alpha + beta + gamma + delta = N)
    (a : ExactProfileAddress N alpha beta gamma delta)
    (S : Finset (ZMod p))
    (hSfree : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      x + y = 2 * z → x = z ∧ z = y)
    (hlarge :
      6 *
          ((∏ l : Fin 3,
            Nat.card
              {b : MarginalAddress N alpha beta gamma delta //
                b.1 l = a.1.1 l}) : ℝ) ≤
        (S.card : ℝ)) :
    ∃ q : HashState p N,
      ∃ kept : Finset (CyclicAmbientEdge N alpha beta gamma delta),
        kept ⊆ retainedTarget p N alpha beta gamma delta S q ∧
        (∀ i : Fin 3,
          Function.Injective (fun e : kept ↦ cyclicModeWord e.1 i)) ∧
        (∀ x y z : kept,
          CyclicCoordinatewiseSupported x.1 y.1 z.1 →
            x = y ∧ y = z) ∧
        ((targetFinset N alpha beta gamma delta).card : ℝ) *
            ((S.card : ℝ) / (2 * ((p ^ 2 : ℕ) : ℝ))) ≤
          (kept.card : ℝ) := by
  sorry
