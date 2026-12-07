-- Prove2me | Theorems.hex_d5.hex_de.Thm_TermCycDich_Supplement_theorem_3_9
-- name    : TermCycDich.Supplement.theorem_3_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-11-16T00:51:35.685119+00:00
-- url     : https://prove2.me/theorems/d5de944b-742b-470c-831d-65da9911dec1
-- title:
--   Theorem 3.9 — a vital instance of bidimensionality $b$ and treewidth $\ge f_{3.9}(b,w)\in\mathrm{poly}(b)\cdot w$ has a thirsty $(w,b)$-village
-- statement:
--   There is a function $f_{3.9}:\mathbb N^2\to\mathbb N$ with $f_{3.9}(b,w)\in\mathrm{poly}(b)\cdot w$ such that for all integers $b\ge1$ and $w\ge3$: if $(G,R)$ is a vital instance of Terminal Cyclability with
--
--   $$\mathrm{tw}(G)\ge f_{3.9}(b,w)\qquad\text{and}\qquad \mathrm{bidim}(G,R)=b,$$
--
--   then $(G,R)$ has a thirsty $(w,b)$-village: a $(w,b)$-village whose rendition is refined to single edges inside $\Delta$, whose concentric cycles are tight with traces in the interior of $\Delta$, and in which the subpaths of the solution inside $\Delta$ form a dry $w$-well.
--
--   This refinement controls how the unique solution crosses the concentric cycles; Theorem 4.3 then bounds $w$ logarithmically, which yields Theorem 1.3.
--
--   **Formalization Note** As in Theorem 3.8, the functions $\mathrm{apex}_{2.4}$, $\mathrm{depth}_{2.4}$ of Proposition 2.4 are existentially quantified with their polynomial bound.
--
--   Differences from the source:
--   - reading: the functions apex2.4, depth2.4 of the cited Proposition 2.4 [GPW26], with apex2.4(k,t,r), depth2.4(k,t,r) ∈ poly(k + t + r) → ∃ apex depth : ℕ → ℕ → ℕ → ℕ and a polynomial p with natural coefficients, apex(k,t,r), depth(k,t,r) ≤ p(k + t + r); reason: the paper fixes these functions only through Proposition 2.4's existence statement and this bound
--   - reading: f(b, w) ∈ poly(b) · w → f(b, w) ≤ q(b) · w for a polynomial q with natural coefficients, for all b ≥ 1, w ≥ 3; reason: the poly convention of the published Theorem 1.3
--   - encoding: tw(G) ≥ f(b, w) → every k with TreewidthLE G k satisfies f(b, w) ≤ k; reason: equivalent to tw(G) ≥ f(b, w)
--   - encoding: surface Σ, Σ-rendition ρ of G − A, traces, C-discs → a type X with IsSurface, the supplement's Rendition of minusVerts G A, traces as relations ('some trace' where a trace is asserted to lie somewhere), the C-disc inside the specified disc; Euler genus < g as Σ(h,c) minus open discs with 2h + c < g; reason: the paper defines traces only up to a slight push; every property used is invariant under the push; Euler genus of a surface with boundary is that of its capped surface
--   - reading: the cycles of C are tight; W is a dry w-well with the induced rendition ρ_Δ → tightness for C_i-paths of the crop by Δ; legs as path subgraphs of S; well conditions stated through ρ inside Δ; the drained condition for every choice of the interior Δ_P; reason: tightness is asserted for the village's rendition inside Δ (the proof obtains it there by Proposition 3.4); ρ_Δ draws exactly these paths and cycles in the cells of ρ inside Δ; Δ_P is unique
-- source:
--   Bentert–Cavallaro–Wiederrecht, A Dichotomy for Terminal Cyclability, arXiv:2611.06234 (held version, sha256 34a10f1a…4d4ea1), Theorem 3.9, p.27 (PDF 29); thirsty villages p.27 (PDF 29); wells pp.24–25 (PDF 26–27)

import Mathlib
import Definitions.hex_52.hex_94.Def_RobertsonSeymour1986_GM5_TreewidthLE
import Definitions.hex_3e.hex_6e.Def_TermCycDich_Supplement_Thirsty

namespace TermCycDich

namespace Supplement

open GMSTFramework.LocalStructure

/-- **Theorem 3.9** (large treewidth yields a thirsty village).

Bentert–Cavallaro–Wiederrecht, *A Dichotomy for Terminal Cyclability*, arXiv:2611.06234 (held
version, sha256 34a10f1a…4d4ea1), Theorem 3.9, p.27 (PDF 29): "There exists a function
f3.9 : N² → N such that for all integers b ≥ 1 and w ≥ 3, if (G, R) is a vital instance of
Terminal Cyclability with tw(G) ≥ f3.9(b, w) and bidim(G, R) = b, then there exists a thirsty
(w, b)-village for (G, R). Moreover, f3.9(b, w) ∈ poly(b) · w."

**Formalization Note**
* The thirsty village (`IsThirstyVillage`, built on `IsVillage`) refers to the functions
  `apex2.4`, `depth2.4` of the cited
  Proposition 2.4 [GPW26], which the paper fixes only by their existence and the bound
  `apex2.4(k,t,r), depth2.4(k,t,r) ∈ poly(k + t + r)`; they are therefore quantified as some
  functions bounded by a polynomial `p` in `k + t + r`.
* `f3.9(b, w) ∈ poly(b) · w`: `f(b, w) ≤ q(b) · w` for a polynomial `q` with natural coefficients,
  for all `b ≥ 1`, `w ≥ 3`.
* `tw(G) ≥ f`: every tree-decomposition width `k` achieved by `G` (public `TreewidthLE G k`)
  satisfies `f ≤ k`.
* The surface `Σ` is a type `X` with a topology; the rendition is of `G − A` (public
  `minusVerts`). -/
theorem theorem_3_9 :
    ∃ (apex depth : ℕ → ℕ → ℕ → ℕ) (p : Polynomial ℕ),
      (∀ k t r, apex k t r ≤ p.eval (k + t + r) ∧ depth k t r ≤ p.eval (k + t + r)) ∧
      ∃ (f : ℕ → ℕ → ℕ) (q : Polynomial ℕ),
        (∀ b w, 1 ≤ b → 3 ≤ w → f b w ≤ q.eval b * w) ∧
        ∀ b w : ℕ, 1 ≤ b → 3 ≤ w →
          ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (R : Set V),
            IsVital G R → (∀ k, RobertsonSeymour1986.GM5.TreewidthLE G k → f b w ≤ k) →
            bidim G R = b →
            ∃ (u : V) (S : G.Walk u u) (A : Finset V) (X : Type) (_ : TopologicalSpace X)
              (ρ : Rendition X (minusVerts G (A : Set V))) (Δ : Set X)
              (C : Fin w → G.Subgraph),
              IsThirstyVillage apex depth w b G R S A X ρ Δ C := by sorry

end Supplement

end TermCycDich
