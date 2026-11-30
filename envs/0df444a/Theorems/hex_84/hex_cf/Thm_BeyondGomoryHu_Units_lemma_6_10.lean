-- Prove2me | Theorems.hex_84.hex_cf.Thm_BeyondGomoryHu_Units_lemma_6_10
-- name    : BeyondGomoryHu.Units.lemma_6_10
-- status  : Open
-- author  : @mikedeng1
-- created : 2026-11-11T06:52:26.802201+00:00
-- url     : https://prove2.me/theorems/84cfc4ba-18f1-4927-90e3-0dee62a9ceee
-- title:
--   Lemma 6.10 — comparability with two tied components (corrected: S-cut meets S on both sides)
-- statement:
--   Throughout, $G=(V,E,w)$ is a connected undirected graph with positive integer weights (the standing assumption of Section 2), $\mu$ is a non-leaf node of the skeleton hierarchy $\mathcal T$ and $(H_\mu,\pi_\mu)$ is a connectivity carcass of $\mu$. Let $\alpha$ be a child of $\mu$ (a nonempty node of $H_\mu$) with $x,y\in\alpha$, and $\preceq=\preceq_{(x,y)}$.
--
--   If $v$ is tied to two $\alpha$-components $T_1\ne T_2$, then either $T_1$, $T_2$ and $v$ are all in one $x,y$-unit, or
--   $$T_1\prec v\prec T_2\quad\text{or}\quad T_2\prec v\prec T_1.$$
--
--   **Formalization Note.** The carcass is a hypothesis `IsCarcass G μ K` (the properties of Theorems 2.2–2.3); a projection is stored by its two endpoints and its nodes/edges are those of the unique proper path between them. A component is a set of nodes of $H_\mu$, identified with the set of terminals it contains (`compTerms`) when compared with vertex sets. Relations between sets use `SameUnitSets` and `SetPrec` (all pairs).
--
--   Differences from the source:
--   - correction: an S-cut is a set A with A ∩ S = ∅ and Ā ∩ S ≠ ∅ (p. 3, as printed) → an S-cut meets S on both sides: A ∩ S ≠ ∅ and Ā ∩ S ≠ ∅ (IsCut); reason: as printed, A = ∅ is an S-cut of capacity 0, so in the connected path a–b (weight 1) with S = {a,b} the only S-mincut is ∅; then no (x,y)-mincut exists and Theorem 2.2 fails; every proof (e.g. App. B, "s1 ∈ S ∩ A, s2 ∈ S ∩ Ā") uses the corrected definition
--   - encoding: G = (V, E, w) with w : E → Z+ → a finite vertex type V (Fin n in the goal) and a symmetric weight function w : V → V → ℕ, 0 meaning no edge; reason: same capacities of every vertex set: parallel edges add up and loops cross no cut
--   - generalization: the carcass of µ (the skeleton H_µ of Theorem 2.2 with the projections of Theorem 2.3) → any carcass data K satisfying IsCarcass G µ K, i.e. the properties listed in Theorems 2.2 and 2.3; reason: the paper uses only these properties ("It assumes only the preliminary tools from Section 2 as black boxes", p. 4); its carcass satisfies them, so the statement specializes to the source
--   - encoding: µ a non-leaf node of T, α its child that is a nonempty node of H_µ with x, y ∈ α → µ a node of T with |µ| ≥ 2, carcass K of µ, a node a of H_µ with x, y ∈ terms(a); reason: the children of µ are the nonempty nodes of H_µ (Theorem 2.2); same instances
-- source:
--   Koustav Bhanja, Merav Parter, Asaf Petruschka, STOC 2027 submission #1544 (October 2026), Lemma 6.10 (Comparability with two tied components), p. 25 (PDF 27)

import Mathlib
import Definitions.hex_f3.hex_f3.Def_BeyondGomoryHu_Units_Hierarchy

set_option autoImplicit false

namespace BeyondGomoryHu.Units

theorem lemma_6_10 {V : Type} [Fintype V] [DecidableEq V] (G : WGraph V) (hG : G.Connected) (μ : Finset V) (hμ : IsNode G μ) (hμ2 : 2 ≤ μ.card)
    {N : Type} [Fintype N] (K : Carcass V N) (hK : IsCarcass G μ K)
    (a : N) (x y : V) (hx : x ∈ K.terms a) (hy : y ∈ K.terms a) (T₁ T₂ : Set N) (h₁ : IsAlphaComp K a T₁)
    (h₂ : IsAlphaComp K a T₂) (h₁₂ : T₁ ≠ T₂) (v : V) (hv₁ : Tied K T₁ v) (hv₂ : Tied K T₂ v) :
    SameUnitSets G x y (compTerms K T₁ ∪ compTerms K T₂ ∪ {v})
        (compTerms K T₁ ∪ compTerms K T₂ ∪ {v}) ∨
      (SetStrict G x y (compTerms K T₁) {v} ∧ SetStrict G x y {v} (compTerms K T₂)) ∨
      (SetStrict G x y (compTerms K T₂) {v} ∧ SetStrict G x y {v} (compTerms K T₁)) := by sorry

end BeyondGomoryHu.Units
