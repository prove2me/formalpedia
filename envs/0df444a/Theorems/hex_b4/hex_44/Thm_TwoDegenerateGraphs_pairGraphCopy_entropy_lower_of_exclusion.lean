-- Prove2me | Theorems.hex_b4.hex_44.Thm_TwoDegenerateGraphs_pairGraphCopy_entropy_lower_of_exclusion
-- name    : TwoDegenerateGraphs.pairGraphCopy_entropy_lower_of_exclusion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:43.893326+00:00
-- url     : https://prove2.me/theorems/b444c448-e659-4fc4-9df5-4fe7d540facf
-- title:
--   TwoDegenerateGraphs.pairGraphCopy_entropy_lower_of_exclusion
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | CompactnessAndDegeneracy | external Lean 4.33.1 validation; bundle SHA256 86bc545d4a19897e327d6a4e4f158eea1a7dff6ffc50a29b8e2a28c393e047b3

import Mathlib
import Definitions.hex_da.hex_d1.Def_CompactnessAndDegeneracy
set_option autoImplicit true
open TwoDegenerateGraphs
open Filter Finset SimpleGraph
open scoped Topology
attribute [local instance] Classical.propDecidable

theorem TwoDegenerateGraphs.pairGraphCopy_entropy_lower_of_exclusion
    {baseSize depth dimension radius : ℕ}
    (retained : Set (Bool × HammingWord dimension))
    (copy : SimpleGraph.Copy
      (pairParentSystem baseSize depth).graph
      (retainedHammingHost dimension radius retained))
    (layer : Fin depth)
    (reference :
      PairLayer (Fintype.card (PairLayer baseSize layer.val)) 1)
    (threshold : ℝ)
    (hexclusion :
      retained ∉
        badPairLayerRetentionEvent
          (Fintype.card (PairLayer baseSize layer.val)) dimension
          (pairGraphCopyChildSide retained copy layer reference)
          threshold) :
    threshold <
      pairChildArrayEntropy
        (pairGraphCopyParentWords retained copy layer)
        (pairGraphCopyChildWords retained copy layer) := by sorry
