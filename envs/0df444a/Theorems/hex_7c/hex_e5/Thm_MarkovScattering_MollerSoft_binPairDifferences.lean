-- Prove2me | Theorems.hex_7c.hex_e5.Thm_MarkovScattering_MollerSoft_binPairDifferences
-- name    : MarkovScattering.MollerSoft.binPairDifferences
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:20:53.791949+00:00
-- url     : https://prove2.me/theorems/7ce5a1d3-c29f-58f2-880a-6ad480681b17
-- title:
--   Pairwise formula for the soft slope of a binned spin asymmetry
-- statement:
--   For finite bin weights $w_i$ of nonzero total $W$, hard asymmetries $A_i$ and radiators $B_i$, the normalized reweighting coefficient is the sum of $w_iw_j(A_i-A_j)(B_i-B_j)$ over ordered pairs divided by $2W^2$. Physical applications use a common photon measurement and fixed hard bins.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/MarkovScattering/MollerSoftBin.lean#L20-L34

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open scoped BigOperators

theorem MarkovScattering.MollerSoft.binPairDifferences
    {ι : Type*} (s : Finset ι) (w A B : ι → ℝ) (hw : (∑ i ∈ s, w i) ≠ 0) :
    (∑ i ∈ s, w i * A i * B i) / (∑ i ∈ s, w i) -
      (∑ i ∈ s, w i * A i) * (∑ i ∈ s, w i * B i) / (∑ i ∈ s, w i) ^ 2 =
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * (A i - A j) * (B i - B j)) /
      (2 * (∑ i ∈ s, w i) ^ 2) := by sorry
