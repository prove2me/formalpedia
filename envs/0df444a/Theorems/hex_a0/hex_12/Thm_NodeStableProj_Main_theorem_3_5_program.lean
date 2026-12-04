-- Prove2me | Theorems.hex_a0.hex_12.Thm_NodeStableProj_Main_theorem_3_5_program
-- name    : NodeStableProj.Main.theorem_3_5_program
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T17:35:41.008837+00:00
-- url     : https://prove2.me/theorems/a012daf4-45b4-559f-b95e-df5bca187774
-- title:
--   Theorem 3.5 (program part) — the release mechanism runs in O(m log(n/δ)) on the real RAM
-- statement:
--   There is an admissible program on the unit-cost randomized real RAM such that:
--
--   1. for some fixed fallback rules $F(\hat D)$, one for each degree bound $\hat D$ (each a maximal $\hat D$-bounded subgraph rule), for every integer $D\ge1$, all $\varepsilon,\delta\in(0,1)$ and every encoding of a graph $G$, the law of the program's release output is the idealized release law of $G$ (`NodeStableProj.Release.idealRelease`);
--   2. for all $c,c'>0$ there is a constant $C$ such that for all such inputs with $n,m\ge2$, $n\le c'm$, $\delta\le1/2$ and $\varepsilon\ge c/n$, every run halts within $C\,m\log(n/\delta)$ steps.
--
--   **Formalization Note.** This is the implementation part of Theorem 3.5 on its own: the privacy and utility properties of the idealized release law are what remains of the theorem once this program exists. The paper names no machine.
-- source:
--   Theorem 3.5 and Appendix C of "Node Differential Privacy via Node-Stable Graph Projections" (STOC 2027 submission 1257), pp. 12, 33-35, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1257.pdf

import Mathlib
import Definitions.hex_72.hex_4d.Def_NodeStableProj_Main_Release

open MeasureTheory NodeStableProj.Release

namespace NodeStableProj.Main

theorem theorem_3_5_program :
    ∃ P : Program, Admissible P ∧
    (∃ F : ℕ → Graph → Graph, (∀ Dh : ℕ, IsFallbackRule (Dh : ℝ) (F Dh)) ∧
      ∀ (D : ℕ) (ε δ : ℝ) (G : Graph) (vs : List ℕ) (es : List (ℕ × ℕ)),
        1 ≤ D → 0 < ε → ε < 1 → 0 < δ → δ < 1 → IsEncoding G vs es →
        releaseProgramLaw P D ε δ vs es = idealRelease F D ε δ G) ∧
    (∀ c c' : ℝ, 0 < c → 0 < c' → ∃ C : ℝ, ∀ (D : ℕ) (ε δ : ℝ) (G : Graph) (vs : List ℕ)
      (es : List (ℕ × ℕ)),
      1 ≤ D → 0 < ε → ε < 1 → 0 < δ → δ < 1 → IsEncoding G vs es →
      2 ≤ G.V.card → 2 ≤ G.E.card → (G.V.card : ℝ) ≤ c' * G.E.card →
      δ ≤ 1 / 2 → c / G.V.card ≤ ε →
      HaltsWithin P (releaseInit D ε δ vs es)
        (C * G.E.card * Real.log (G.V.card / δ))) := by sorry

end NodeStableProj.Main
