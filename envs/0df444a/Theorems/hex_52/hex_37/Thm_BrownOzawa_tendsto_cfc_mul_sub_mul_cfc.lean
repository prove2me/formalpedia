-- Prove2me | Theorems.hex_52.hex_37.Thm_BrownOzawa_tendsto_cfc_mul_sub_mul_cfc
-- name    : BrownOzawa.tendsto_cfc_mul_sub_mul_cfc
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T22:04:23.470193+00:00
-- url     : https://prove2.me/theorems/5237eeca-8b46-5843-bb0d-b87c9317fbdb
-- title:
--   Continuous functions of an asymptotically central net of positive contractions are asymptotically central
-- statement:
--   Let $A$ be a unital C$^*$-algebra, $x\in A$, and $(e_i)_{i}$ a net in $A$ of positive contractions ($0\le e_i$, $\|e_i\|\le1$) with
--   $$\|e_ix-xe_i\|\to0 .$$
--   Then for every real function $g$ that is continuous on $[0,1]$,
--   $$\|g(e_i)x-xg(e_i)\|\to0,$$
--   where $g(e_i)$ is defined by the continuous functional calculus.
--
--   This is the first step of the proof of Proposition 1.2.2, where it is applied to $g(t)=t^{1/2}$ and $g(t)=(1-t)^{1/2}$. The proof follows the book: polynomials first, by an explicit commutator estimate, then Weierstrass approximation.
--
--   **Formalization Note** The net is a function $e\colon\iota\to A$ together with a filter $l$ on $\iota$, and $g(e_i)$ is `cfc g (e i)`. Only the values of $g$ on $[0,1]\supseteq\sigma(e_i)$ matter.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, first step of the proof of Proposition 1.2.2, p. 2. Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

import Definitions.hex_c8.hex_f4.Def_BrownOzawa_Quasicentral
import Mathlib

open scoped Polynomial
open Filter Topology Polynomial

noncomputable section

section
open BrownOzawa

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem BrownOzawa.tendsto_cfc_mul_sub_mul_cfc {x : A} {ι : Type*} {l : Filter ι} {e : ι → A}
    (he0 : ∀ i, 0 ≤ e i) (he1 : ∀ i, ‖e i‖ ≤ 1)
    (hqc : Tendsto (fun i => e i * x - x * e i) l (𝓝 0)) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) :
    Tendsto (fun i => cfc g (e i) * x - x * cfc g (e i)) l (𝓝 0) := by sorry
