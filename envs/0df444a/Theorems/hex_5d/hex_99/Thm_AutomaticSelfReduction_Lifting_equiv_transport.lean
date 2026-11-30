-- Prove2me | Theorems.hex_5d.hex_99.Thm_AutomaticSelfReduction_Lifting_equiv_transport
-- name    : AutomaticSelfReduction.Lifting.equiv_transport
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:21:36.337482+00:00
-- url     : https://prove2.me/theorems/5d9971ed-22d6-56e3-afdb-33fe6e3ddfc2
-- title:
--   Transport of algorithms along a renaming of labels
-- statement:
--   Let $\Pi_1$ and $\Pi_2$ be problems for $(\Delta,\delta)$-biregular graphs that coincide up to a renaming of labels, i.e. a bijection $\varphi:\Sigma_1\to\Sigma_2$ such that a configuration $C$ lies in a constraint of $\Pi_1$ if and only if $\varphi(C)$ lies in the corresponding constraint of $\Pi_2$. Then for every $T$-round algorithm $A$ for $\Pi_2$ the algorithm $A'=\varphi^{-1}\circ A$ for $\Pi_1$ has the same expected error as $A$ on every graph, and it outputs valid white configurations everywhere whenever $A$ does.
--
--   This is how Observation 4.1 is used to read an algorithm for $R(\Pi)$ as an algorithm for the colour-swapped problem, and back.
-- source:
--   Balliu, d'Amore, Olivetti, Distributed Lower Bounds via Automatic Self-Reduction, STOC 2027 submission #338, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/338.pdf, Observation 4.1 (printed p. 11): problems equal up to renaming of labels

import Definitions.hex_b3.hex_49.Def_AutomaticSelfReduction_Lifting_Local

open MeasureTheory

namespace AutomaticSelfReduction.Lifting

theorem equiv_transport {S : Type} [MeasurableSpace S] (μ : Measure S) {L₁ L₂ : Type}
    [DecidableEq L₁] [DecidableEq L₂] {Δ δ T : ℕ} {P₁ : Problem L₁ Δ δ} {P₂ : Problem L₂ Δ δ}
    (e : Problem.Equiv P₁ P₂) (A : Algorithm S L₂ Δ δ T) :
    ∃ A' : Algorithm S L₁ Δ δ T, (A.WhiteValid P₂ → A'.WhiteValid P₁) ∧
      ∀ {n : ℕ} (G : Instance n Δ δ), expError P₁ μ A' G = expError P₂ μ A G := by sorry

end AutomaticSelfReduction.Lifting
