-- Prove2me | Theorems.hex_6c.hex_9f.Thm_FiniteEnergyPlane_contDiff_smul_of_tsupport_subset
-- name    : FiniteEnergyPlane.contDiff_smul_of_tsupport_subset
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T23:25:18.584755+00:00
-- url     : https://prove2.me/theorems/6c9fdfe6-65dd-5c8e-ac71-014399ad6c04
-- title:
--   A cutoff times a map smooth on an open set is smooth
-- statement:
--   Let $E$, $G$ be real normed spaces, $W\subseteq E$ open, $n\in\mathbb{N}\cup\{\infty,\omega\}$, $\chi:E\to\mathbb{R}$ a $C^n$ function with $\operatorname{tsupport}\chi\subseteq W$, and $h:E\to G$ a map that is $C^n$ on $W$. Then $x\mapsto \chi(x)\,h(x)$ is $C^n$ on all of $E$.
--
--   This is the standard way to globalize locally defined smooth data with a cutoff; it is the vector-valued version of `JHolomorphic.contDiff_mul_of_tsupport_subset`.
--
--   **Formalization Note** `tsupport` is the closure of the support; $n$ ranges over `WithTop ℕ∞`.
-- source:
--   U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3 (Lemma 3.5)

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Support

namespace FiniteEnergyPlane

open Topology
open scoped ContDiff

/-- A cutoff times a map that is smooth only on an open set. Let `χ : E → ℝ` be `C^n` with
`tsupport χ ⊆ W`, where `W` is open, and let `h : E → G` be `C^n` on `W`. Then `x ↦ χ x • h x` is
`C^n` on all of `E`. -/
theorem contDiff_smul_of_tsupport_subset {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n : WithTop ℕ∞} {W : Set E} (hW : IsOpen W)
    {χ : E → ℝ} {h : E → G} (hχ : ContDiff ℝ n χ) (hχW : tsupport χ ⊆ W)
    (hh : ContDiffOn ℝ n h W) : ContDiff ℝ n (fun x => χ x • h x) := by
  sorry

end FiniteEnergyPlane
