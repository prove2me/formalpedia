-- Prove2me | Theorems.hex_4d.hex_ae.Thm_NullConeRadiative_spherical_entropy_chernoff_asymptotic
-- name    : NullConeRadiative.spherical_entropy_chernoff_asymptotic
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T04:00:30.099219+00:00
-- url     : https://prove2.me/theorems/4dae51ea-f052-4da6-9fe7-8c72900a92b7
-- title:
--   Finite spherical Fock sublevels and the sharp large-area Chernoff bound
-- statement:
--   For the two-polarization spherical spectrum, let O(s) contain all finite occupation vectors with total physical frequency at most 2/π. At every s > 0 this set is finite, and log of its cardinality is bounded by the infimum over positive inverse temperature of the Bose thermal bound. Dividing this infimum by s^(3/4) gives a limit of (4/3)(4π⁴/15)^(1/4)(2/π)^(3/4).
-- source:
--   Edwin Rosero, Theorem 6.2, Audit 2, paper.tex lines 224–239 at eb2d07200be56ba68146c8dd989cdd7b19d5ca1c. The infimum is the Chernoff upper bound on the microcanonical entropy. The proof uses the accepted spectral sublevel, thermal, occupation and finite partition theorems. https://github.com/walkthroughwonder/wolfram-nullcone-qg-2611.34924/blob/eb2d07200be56ba68146c8dd989cdd7b19d5ca1c/paper.tex#L224-L239 https://doi.org/10.5281/zenodo.24607081

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.LeftRightNhds

open Real Set Filter
open scoped Topology

theorem NullConeRadiative.spherical_entropy_chernoff_asymptotic :
    let Mode := (_ : ℕ) × (q : ℕ) × (Fin (2*(q+2)+1) × Fin 2)
    let ω := fun i : Mode => Real.sqrt (((i.1:ℝ)+1)^2 + ((i.2.1:ℝ)+1)*((i.2.1:ℝ)+4))
    let Q : ℝ := 2/Real.pi
    let b := fun (t : ℝ) (i : Mode) => -Real.log (1-Real.exp (-(t*ω i)))
    let B := fun t : ℝ => ∑' i, b t i
    let V := fun s : ℝ => sInf ((fun β : ℝ => β*Q + B (β/s)) '' Ioi 0)
    let O := fun s : ℝ => {n : Mode →₀ ℕ | n.sum (fun i k => (k:ℝ)*(ω i/s)) ≤ Q}
    (∀ s > 0, (O s).Finite ∧ Real.log ((O s).ncard : ℝ) ≤ V s) ∧
      Tendsto (fun s : ℝ => V s / s^((3:ℝ)/4)) atTop
        (𝓝 ((4/3 : ℝ)*(4*Real.pi^4/15)^((1:ℝ)/4)*(2/Real.pi)^((3:ℝ)/4))) := by sorry
