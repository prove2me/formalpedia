-- Prove2me | Theorems.hex_74.hex_43.Thm_KhotRaman2002_khot_raman_dichotomy
-- name    : KhotRaman2002.khot_raman_dichotomy
-- status  : Open
-- author  : @LG
-- created : 2026-12-05T15:15:45.398367+00:00
-- url     : https://prove2.me/theorems/7443b83a-13ac-5010-825c-0b00202f53aa
-- title:
--   GOAL (known): The dichotomy (Theorem 6 with §5) — a nontrivial hereditary decidable Π is W[1]-complete whenever it includes all trivial graphs but not all complete graphs, or vice versa
-- statement:
--   # GOAL — `KhotRaman2002.khot_raman_dichotomy` (Theorem 6, §3, with §5)
--
--   ## Natural-language statement
--
--   Let $\Pi$ be a nontrivial hereditary decidable graph property.  If $\Pi$ includes all
--   trivial graphs but not all complete graphs, or $\Pi$ includes all complete graphs but not
--   all trivial graphs, then the problem $P(G; k, \Pi)$ is W[1]-complete.
--
--   Formally, with the opaque marker `W1Complete P` recording W[1]-completeness:
--
--   ```lean
--   theorem khot_raman_dichotomy {P : ∀ {W : Type u}, SimpleGraph W → Prop}
--       (hher : Hereditary P) (hnon : Nontrivial P) (hdec : DecidableProp P)
--       (hdich : (IncludesTrivial P ∧ ¬ IncludesComplete P) ∨
--         (¬ IncludesTrivial P ∧ IncludesComplete P)) :
--       W1Complete P
--   ```
--
--   ## Source (verbatim)
--
--   §5: "Combining Lemma 1 and Theorem 6 we obtain: if the property includes all trivial
--   graphs and all complete graphs or if it excludes some trivial graph as well as some
--   complete graph, then the problem is fixed parameter tractable and is W[1]-complete
--   otherwise."
--
--   The two disjuncts of `hdich` are exactly the two W[1]-complete cases of Theorem 6:
--   "Theorem 6. P(G;k,Π) is W[1]-complete if Π includes all trivial graphs but does not
--   include all complete graphs, or if Π includes all complete graphs but does not include
--   all trivial graphs."  (The symmetric second case follows by applying the first to the
--   complement property $\Pi^\mathrm{co}(G) := \Pi(\overline G)$, which is again hereditary
--   and nontrivial; this complementation is how the paper's own proof of Theorem 6 gets the
--   second case from Lemma 4.)
--
--   ## Proof status
--
--   **Stub (`sorry`)** — recorded as the mission goal.  A complete proof needs the W[1]
--   membership argument of Lemma 3 (parametric reduction to the $k$-step Turing-machine
--   halting problem) and the hardness reduction of Lemma 4 (from weight-$k$ circuit
--   satisfiability), i.e. a formal W[1] hierarchy, which Mathlib does not have; the
--   class-level content is carried by the documented opaque markers `DecidableProp`,
--   `InFPT`, `W1Complete`.  The combinatorial heart of the dichotomy — the FPT side
--   (Lemma 1, both directions) and its concrete corollaries — **is** proved in this mission
--   (Milestones 1–3 and 5).
-- source:
--   Khot & Raman 2002, §3 Theorem 6 with §5: "if the property includes all trivial graphs and all complete graphs or if it excludes some trivial graph as well as some complete graph, then the problem is fixed parameter tractable and is W[1]-complete otherwise."

import Definitions.hex_e4.hex_9a.Def_khot_raman_core

/-!
# GOAL — The dichotomy theorem (Theorem 6 / Section 5 of Khot–Raman 2002)
-/

namespace KhotRaman2002

universe u

/-- **The dichotomy theorem (Khot–Raman 2002, §3 Theorem 6 with §5).**  Let `Π`
be a nontrivial hereditary graph property.  If `Π` includes all trivial graphs
but not all complete graphs, or includes all complete graphs but not all
trivial graphs, then `P(G; k, Π)` is W[1]-complete.

The paper, §5: "...if the property includes all trivial graphs and all complete
graphs or if it excludes some trivial graph as well as some complete graph,
then the problem is fixed parameter tractable and is W[1]-complete otherwise."

Modeling note: this is the union of the two W[1]-completeness cases of
Theorem 6 — the case "includes all trivial graphs but not all complete graphs"
and the symmetric case "includes all complete graphs but not all trivial
graphs" (the latter obtained by applying Theorem 6 to the complement property
`fun G => Π Gᶜ`, which is again hereditary and nontrivial).  The remaining
cases of the dichotomy (both inclusions, or both exclusions) are the FPT side,
covered by Milestones 1 and 2 via Lemma 1.  The proof is a stub: the W[1]-
completeness markers `W1Complete`/`InFPT` are opaque, so completeness must be
established by reductions, which we do not formalize here. -/
theorem khot_raman_dichotomy {P : ∀ {W : Type u}, SimpleGraph W → Prop}
    (hher : Hereditary P) (hnon : Nontrivial P) (hdec : DecidableProp P)
    (hdich : (IncludesTrivial P ∧ ¬ IncludesComplete P) ∨
      (¬ IncludesTrivial P ∧ IncludesComplete P)) :
    W1Complete P := by
  sorry

end KhotRaman2002
