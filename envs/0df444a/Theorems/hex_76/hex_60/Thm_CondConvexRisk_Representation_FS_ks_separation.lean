-- Prove2me | Theorems.hex_76.hex_60.Thm_CondConvexRisk_Representation_FS_ks_separation
-- name    : CondConvexRisk.Representation.FS.ks_separation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:39:08.507253+00:00
-- url     : https://prove2.me/theorems/7660c3dd-b68f-4d3a-9c38-5e25c0f8417c
-- title:
--   Krein–Šmulian separation in $L^\infty$: a convex set with $L^2$-closed bounded parts is separated from a ball by an $L^1$ functional
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space and $C\subseteq L^2(P)$ a convex set all of whose elements are essentially bounded. Assume that for every $R\in\mathbb R$ the bounded part
--
--   $$C\cap\{g:|g|\le R\ P\text{-a.s.}\}$$
--
--   is closed in $L^2(P)$, and that for some $\delta>0$ no element of $C$ satisfies $|g|\le\delta$ a.s. Then there is an integrable $z$ such that
--
--   $$E_P[zg]\ge 1\qquad\text{for all }g\in C.$$
--
--   This is the Krein–Šmulian theorem in the form needed for convex risk measures on $L^\infty$: closedness of the bounded parts (which follows from the Fatou property) suffices for separation by a $\sigma(L^\infty,L^1)$-continuous functional, i.e. by an $L^1$ density.
-- source:
--   Föllmer–Schied, Stochastic Finance (2002), proof of Theorem 4.26, step (c)⇒(d) via the Krein–Šmulian theorem; Conway, A Course in Functional Analysis, Thm V.12.1

import Mathlib

open MeasureTheory Filter Topology

namespace CondConvexRisk.Representation.FS

theorem ks_separation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (C : Set (Lp ℝ 2 P)) (hC : Convex ℝ C)
    (hcl : ∀ R : ℝ, IsClosed (C ∩ {g : Lp ℝ 2 P | ∀ᵐ ω ∂P, |g ω| ≤ R}))
    (hbdd : ∀ g ∈ C, ∃ R : ℝ, ∀ᵐ ω ∂P, |g ω| ≤ R)
    (δ : ℝ) (hδ : 0 < δ) (hdisj : ∀ g ∈ C, ¬ ∀ᵐ ω ∂P, |g ω| ≤ δ) :
    ∃ z : Ω → ℝ, Integrable z P ∧ ∀ g ∈ C, 1 ≤ ∫ ω, z ω * g ω ∂P := by sorry

end CondConvexRisk.Representation.FS
