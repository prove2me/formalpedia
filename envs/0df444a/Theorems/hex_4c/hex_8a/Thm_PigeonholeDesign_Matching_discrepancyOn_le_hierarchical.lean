-- Prove2me | Theorems.hex_4c.hex_8a.Thm_PigeonholeDesign_Matching_discrepancyOn_le_hierarchical
-- name    : PigeonholeDesign.Matching.discrepancyOn_le_hierarchical
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T01:53:00.990155+00:00
-- url     : https://prove2.me/theorems/4c8ab6dd-65da-58f8-ab9c-700f7190b4eb
-- title:
--   Hierarchical greedy matching bound: $d_{A\cap R,B\cap R}\le\frac12(\delta_0|R|+\sum_j\delta_{j+1}I_j)$
-- statement:
--   This is a deterministic multi-scale (hierarchical, greedy) upper bound on the minimum-weight perfect matching between the control and treated subjects of a set, the device behind the "match inside the small squares first, then match the leftover imbalances at the next scale" arguments of the proof of Lemma 5 and of Component 2 of Theorem 9.
--
--   Let $x_0,\dots,x_{T-1}$ be points of a pseudometric space, let $w$ assign each subject to control ($w_t=\mathrm{false}$) or treatment ($w_t=\mathrm{true}$), and let $R$ be a set of subjects with as many control as treated members. Let $\kappa_0,\kappa_1,\dots$ be labellings of the subjects (*levels*), nested in the sense that subjects with the same level-$j$ label have the same level-$(j+1)$ label, and such that every subject has the same level-$J$ label. Suppose that any two subjects of $R$ with the same level-$j$ label are at distance at most $\delta_j$. For a level-$j$ label $v$ write
--   $$I_j(v)=\Big|\#\{t\in R:\kappa_j(t)=v,\ w_t=\mathrm{false}\}-\#\{t\in R:\kappa_j(t)=v,\ w_t=\mathrm{true}\}\Big|$$
--   for the imbalance of the block $\{\kappa_j=v\}$. Then the discrepancy of $R$ (display (1) of the paper restricted to $R$) satisfies
--   $$d_{A\cap R,\,B\cap R}\;\le\;\frac12\Big(\delta_0\,|R|+\sum_{j=0}^{J-1}\delta_{j+1}\sum_{v\in\kappa_j(R)} I_j(v)\Big).$$
--
--   The bound turns a matching problem into counting: the cost of matching at scale $j+1$ is controlled by the imbalances of the blocks at scale $j$. It applies to any nested family of partitions, such as dyadic grids.
--
--   **Formalization Note** The discrepancy is `PigeonholeDesign.Upper.discrepancyOn`, the infimum over bijections between the control and treated subjects of $R$; the levels are a function `key : ℕ → Fin T → κ` into one label type.
-- source:
--   Zhao and Zhou, Pigeonhole Design, arXiv:2201.12936v6, Appendix proof of Lemma 5 (pp. ec18–ec20, the good-square induction) and proof of Theorem 9, Component 2 (pp. ec22–ec24); multi-scale matching as in Ajtai–Komlós–Tusnády, Combinatorica 4 (1984)

import Mathlib
import Definitions.hex_51.hex_75.Def_PigeonholeDesign_Upper_Setting

namespace PigeonholeDesign.Matching

theorem discrepancyOn_le_hierarchical {E κ : Type*} [PseudoMetricSpace E] [DecidableEq κ] {T : ℕ}
    (x : Fin T → E) (w : Fin T → Bool) (R : Finset (Fin T)) (J : ℕ) (key : ℕ → Fin T → κ)
    (δ : ℕ → ℝ)
    (hnest : ∀ j t s, key j t = key j s → key (j + 1) t = key (j + 1) s)
    (htop : ∀ t s, key J t = key J s)
    (hδ : ∀ j t s, t ∈ R → s ∈ R → key j t = key j s → dist (x t) (x s) ≤ δ j)
    (hbal : (R.filter (fun t => w t = false)).card = (R.filter (fun t => w t = true)).card) :
    PigeonholeDesign.Upper.discrepancyOn x w R ≤ (δ 0 * R.card + ∑ j ∈ Finset.range J, δ (j + 1) *
      ∑ v ∈ R.image (key j), |((R.filter (fun t => key j t = v ∧ w t = false)).card : ℝ) -
        (R.filter (fun t => key j t = v ∧ w t = true)).card|) / 2 := by sorry

end PigeonholeDesign.Matching
