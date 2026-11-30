-- Prove2me | Theorems.hex_7e.hex_52.Thm_O3_stage9_pairingAggregate_eq_edgeSum
-- name    : O3.stage9_pairingAggregate_eq_edgeSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:29:21.675562+00:00
-- url     : https://prove2.me/theorems/7e5260ae-d55e-58a5-9125-8e1ca133038b
-- title:
--   O3: stage9 pairing Aggregate eq edge Sum
-- statement:
--   The two pairing sums combine into one edge sum after discrete summation
--   by parts and the exact weighted-gradient identity.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Pairing.lean#L22-L79
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Pairing.lean#L22-L79

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
import Definitions.hex_0e.hex_16.Def_O3_Stage9Pairing
set_option autoImplicit true
open scoped BigOperators
open O3

theorem O3.stage9_pairingAggregate_eq_edgeSum {d : ℕ}
    (n : ℕ) (kappa delta : ℕ → ℝ) (g v : ℕ → Vec d)
    (hdelta : ∀ i, delta i = Stage9Certificate.ogmgDelta kappa i)
    (hweighted : ∀ k, k ≤ n →
      stage9WeightedGradient delta g k = kappa k • stage9P (stage9Theta n) g k) :
    Stage9Certificate.ogmgPairingAggregate n kappa (stage9PairTerm g v) =
      ∑ k ∈ Finset.range n,
        kappa (k + 1) *
          pairing (stage9P (stage9Theta n) g (k + 1) - g (k + 1))
            (v (k + 1) - v k) := by sorry
