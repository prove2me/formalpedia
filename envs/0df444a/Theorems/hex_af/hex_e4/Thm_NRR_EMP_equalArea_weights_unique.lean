-- Prove2me | Theorems.hex_af.hex_e4.Thm_NRR_EMP_equalArea_weights_unique
-- name    : NRR.EMP.equalArea_weights_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:28:58.992937+00:00
-- url     : https://prove2.me/theorems/afe45384-eec8-527b-8f9b-650f5dd88666
-- title:
--   EMP: equal Area weights unique
-- statement:
--   **Uniqueness up to additive constants.** For a planar convex body `K` and pairwise‑distinct
--   sites `s`, any two equal‑area weight vectors differ by a global additive constant.
--
--   Derived directly from the isolated uniqueness core
--   `EMP.powerDiagram_equalArea_weights_unique_core`.
--
--   The `hn : 0 < n` hypothesis is included to match the required public signature; the
--   uniqueness-up-to-constant conclusion does not actually need it (it holds vacuously for `n = 0`
--   via `c = 0`), so it is unused in the proof.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightsUniqueness.lean#L60-L67
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightsUniqueness.lean#L60-L67

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_55.hex_cf.Def_NRR_EMP_EqualAreaWeightCellRigidity
import Definitions.hex_de.hex_91.Def_NRR_EMP_EqualAreaWeightMaxUnion
import Definitions.hex_c0.hex_1b.Def_NRR_EMP_EqualAreaWeightsUniqueness
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}

theorem NRR.EMP.equalArea_weights_unique
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s)
    {w w' : Fin n → ℝ}
    (hw : EMP.IsEqualAreaWeight K s w)
    (hw' : EMP.IsEqualAreaWeight K s w') :
    ∃ c : ℝ, ∀ i, w' i = w i + c := by sorry
