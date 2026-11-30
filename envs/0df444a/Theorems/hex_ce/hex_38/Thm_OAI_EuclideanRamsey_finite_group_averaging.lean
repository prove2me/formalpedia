-- Prove2me | Theorems.hex_ce.hex_38.Thm_OAI_EuclideanRamsey_finite_group_averaging
-- name    : OAI.EuclideanRamsey.finite_group_averaging
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T02:44:41.319982+00:00
-- url     : https://prove2.me/theorems/ce381519-7b12-412c-8416-e65f9432bce3
-- title:
--   Finite group averaging makes orbit differences deep in the derived series and cheap
-- statement:
--   Let $G$ be a group, $N\trianglelefteq G$ a normal subgroup, and $N^{(0)}=N$, $N^{(k+1)}=[N^{(k)},N^{(k)}]$ its derived series (each $N^{(k)}$ is normal in $G$). Fix $r\in\mathbb{N}$ and a *normal cost* $\kappa$ on $N^{(r)}$: a function $\kappa:G\to\mathbb{R}$ with $\kappa\ge0$, $\kappa(1)=0$, and $\kappa(g^{-1})=\kappa(g)$, $\kappa(kgk^{-1})=\kappa(g)$, $\kappa(gh)\le\kappa(g)+\kappa(h)$ for all $g,h\in N^{(r)}$ and $k\in G$.
--
--   Let a finite group $H$ act on a finite set $X$; points $x,y\in X$ are in the same orbit if $y=h\cdot x$ for some $h\in H$. Let $\ell:X\to G$ (the "letters") satisfy $\ell(x)\,\ell(y)^{-1}\in N$ for all $x,y\in X$. A map $w:X\to G$ is an *orbit word of length $m$* over $\ell$ if this follows from the rules: every constant map has length $0$; for each $h\in H$ the translated letter map $x\mapsto\ell(h\cdot x)$ has length $1$; and the pointwise product of orbit words of lengths $m$ and $m'$ has length $m+m'$.
--
--   **Theorem.** For every real $\delta>0$ there are a map $w:X\to G$ and an integer $m>0$ such that $w$ is an orbit word of length $m$ over $\ell$ and, for all $x,y$ in the same $H$-orbit,
--
--   $$
--   w(x)\,w(y)^{-1}\in N^{(r)}\qquad\text{and}\qquad \kappa\bigl(w(x)\,w(y)^{-1}\bigr)\le\delta\,m .
--   $$
--
--   So suitable products of translated letters have all their differences along orbits arbitrarily deep in the derived series of $N$ and arbitrarily cheap relative to their length. In the Euclidean Ramsey classification this averaging step, with $H$ a permutation group, is used to build word families that admit paths of very different weights.
--
--   **Formalization Note** The derived series is `Derived N r`, the cost is a structure `NormalCost (Derived N r)`, orbit words are the inductive predicate `OrbitWords letter w m`, and being in the same orbit is `SameOrbit x y`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/EuclideanRamsey/OrbitAveraging.lean#L289-L306

import Mathlib
import Definitions.hex_0a.hex_24.Def_EuclideanRamsey
import Definitions.hex_dc.hex_a9.Def_OAI_Combinatorics_EuclideanRamsey_TensorNecessity
import Definitions.hex_b5.hex_96.Def_OAI_Combinatorics_EuclideanRamsey_TensorDescent
import Definitions.hex_fd.hex_bf.Def_OAI_Combinatorics_EuclideanRamsey_SmoothingKernel
import Definitions.hex_fa.hex_66.Def_OAI_Combinatorics_EuclideanRamsey_Hessian
import Definitions.hex_c9.hex_f3.Def_OAI_Combinatorics_EuclideanRamsey_DifferentialSplitting
import Definitions.hex_e2.hex_32.Def_OAI_Combinatorics_EuclideanRamsey_SmoothingMatrix
import Definitions.hex_ac.hex_16.Def_OAI_Combinatorics_EuclideanRamsey_LatticeMoments
import Definitions.hex_be.hex_dd.Def_OAI_Combinatorics_EuclideanRamsey_Discretization
import Definitions.hex_63.hex_62.Def_OAI_Combinatorics_EuclideanRamsey_AdicLifting
import Definitions.hex_14.hex_6a.Def_OAI_Combinatorics_EuclideanRamsey_TensorPresentation
import Definitions.hex_64.hex_12.Def_OAI_Combinatorics_EuclideanRamsey_SignedRows
import Definitions.hex_2a.hex_4d.Def_OAI_Combinatorics_EuclideanRamsey_FiniteEuclidean
import Definitions.hex_07.hex_28.Def_OAI_Combinatorics_EuclideanRamsey_PathFractions
import Definitions.hex_f1.hex_2a.Def_OAI_Combinatorics_EuclideanRamsey_DerivedFractions
import Definitions.hex_d2.hex_23.Def_OAI_Combinatorics_EuclideanRamsey_PathWords
import Definitions.hex_8f.hex_a2.Def_OAI_Combinatorics_EuclideanRamsey_UltrafilterStrings
import Definitions.hex_92.hex_f9.Def_OAI_Combinatorics_EuclideanRamsey_PathSynchronization
import Definitions.hex_9e.hex_a1.Def_OAI_Combinatorics_EuclideanRamsey_CornerGroup
import Definitions.hex_55.hex_a3.Def_OAI_Combinatorics_EuclideanRamsey_ColoringCompactness
import Definitions.hex_f6.hex_b5.Def_OAI_Combinatorics_EuclideanRamsey_NormalCost
import Definitions.hex_a6.hex_20.Def_OAI_Combinatorics_EuclideanRamsey_OrbitAveraging

open OAI OAI.EuclideanRamsey
universe uGroup uAction uPoint
open scoped TensorProduct RealInnerProductSpace
open scoped BigOperators
open Real Filter Topology MeasureTheory Polynomial
open Matrix MeasureTheory
open MeasureTheory
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
open MeasureTheory Matrix
open scoped TensorProduct
open scoped BigOperators Pointwise Topology
open MeasureTheory Filter
open scoped BigOperators Pointwise
open scoped BigOperators Topology
open scoped TensorProduct BigOperators
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
open scoped BigOperators RealInnerProductSpace
open Filter
open Set
open scoped BigOperators
variable {G : Type uGroup} {H : Type uAction} {X : Type uPoint} [Group G] [Group H] [MulAction H X] [Fintype H] [Fintype X]

theorem OAI.EuclideanRamsey.finite_group_averaging (N : Subgroup G) [N.Normal] (r : ℕ)
    (c : NormalCost (Derived N r)) (letter : X → G)
    (hletter : ∀ x y,letter x*(letter y)⁻¹∈N) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (w : X → G) (m : ℕ),OrbitWords (H:=H) letter w m ∧ 0 < m ∧
      ∀ x y,SameOrbit (H:=H) x y →
        w x*(w y)⁻¹∈Derived N r ∧ c.cost (w x*(w y)⁻¹)≤δ*m := by sorry
