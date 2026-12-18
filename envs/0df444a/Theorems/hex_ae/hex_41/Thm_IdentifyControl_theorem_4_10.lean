-- Prove2me | Theorems.hex_ae.hex_41.Thm_IdentifyControl_theorem_4_10
-- name    : IdentifyControl.theorem_4_10
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:57:43.417613+00:00
-- url     : https://prove2.me/theorems/ae4161ba-611a-5798-bcdc-3906179464b1
-- title:
--   Theorem 4.10 — testing identifying sets for $s$-$t$-paths is hard, and no $O(|E|^{1-\varepsilon})$-approximation unless P = NP
-- statement:
--   (1) The following problem is NP-hard: given a digraph $G=(V,E)$, nodes $s,t\in V$ and $S\subseteq E$, decide whether $S$ is identifying for $X^{\mathrm{path}}_{G,s,t}$ — in the many-one sense, the language of instances where $S$ is **not** identifying is NP-hard (so "identifying" is coNP-hard).
--
--   (2) Unless $\mathrm P=\mathrm{NP}$, for no $\varepsilon>0$ is there an $O(|E|^{1-\varepsilon})$-approximation for finding a minimum-size identifying set for $X^{\mathrm{path}}_{G,s,t}$ in a digraph: there are no $c>0$, threshold $n_0$ and polynomial-time algorithm that always outputs an identifying set whose size, whenever $|E|\ge n_0$, is at most $c\,|E|^{1-\varepsilon}$ times the minimum size.
--
--   Differences from the source:
--   - reading: 'deciding whether S is identifying is NP-hard' → the language of codes (G, s, t, S) with S not identifying is NP-hard under polynomial-time many-one reductions (published KingTerrain.NPHard.IsNPHard); reason: the proof reduces 'some s-t-path contains e' to 'E ∖ B is not identifying'; under many-one reductions this is what is shown (identifying is coNP-hard), equivalently NP-hardness under Turing reductions
--   - reading: no O(|E|^{1−ε})-approximation → no c > 0, n₀ and polynomial-time algorithm with always-identifying output of size ≤ c·|E|^{1−ε}·|S′| for all identifying S′ whenever |E| ≥ n₀; reason: the standard meaning of the O-notation
--   - encoding: an α-approximation algorithm (polynomial time, feasible output of size at most α·OPT) → a Turing machine of the published CookPvsNP model (polynomial-time computable map or language in P) on binary instance codes over Fin 3 (IdentifyControl.Encoding); reason: the standard model for discrete inputs; the codes are polynomially equivalent to adjacency-list codes
--   - encoding: a digraph G = (V, E) → finite types V, E with tail and head maps (parallel arcs, antiparallel arcs and loops allowed); paths are simple and identified with their arc sets; reason: the paper's proofs use parallel arcs (Theorem 4.10) and simple paths; same instances
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, Theorem 4.10, p. 14 (PDF 15)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_4c.hex_e7.Def_KingTerrain_NPHard_Complexity
import Definitions.hex_6b.hex_3f.Def_IdentifyControl_Complexity

set_option autoImplicit false

namespace IdentifyControl

/-- **Theorem 4.10** (Klimm and Matuschke, arXiv:2602.16311v1, Theorem 4.10, p. 14 (PDF 15)). The
following problem is NP-hard: given a digraph `G = (V, E)`, two nodes `s, t ∈ V` and `S ⊆ E`, decide
whether `S` is identifying for `X^path_{G,s,t}`. Moreover, unless `P = NP`, the following problem
does not admit an `O(|E|^{1−ε})`-approximation for any `ε > 0`: given a digraph `G = (V, E)` and
`s, t ∈ V`, find a minimum-size identifying set for `X^path_{G,s,t}`.

**Formalization Note** First part, reading: under polynomial-time many-one reductions (the
published `KingTerrain.NPHard.IsNPHard` over `CookPvsNP`), what holds (and what the proof shows) is
that the language of codes `(G, s, t, S)` with `S` NOT identifying is NP-hard; equivalently,
deciding "identifying" is coNP-hard, and NP-hard under polynomial-time Turing reductions. Second
part: `O(|E|^{1−ε})` means some constant `c > 0` and threshold `n₀`; for every `ε > 0` there are no
`c > 0`, `n₀` and polynomial-time computable map from codes of `(G, s, t)` to arc-set codes whose
output is always identifying and, whenever `|E| ≥ n₀`, has size at most `c · |E|^{1−ε}` times the
size of every identifying set. -/
theorem theorem_4_10 :
    KingTerrain.NPHard.IsNPHard
        (yesLang IdTestInst.enc
          (fun I : IdTestInst => ¬ IsIdentifying (I.G.toDigraph.Xpath I.s I.t) I.S)) ∧
      (PneNP → ∀ ε : ℝ, 0 < ε → ¬ ∃ (A : List Sym → List Sym) (c : ℝ) (n₀ : ℕ),
        0 < c ∧ CookPvsNP.PolyTimeComputable A ∧
        ∀ I : STInst, ∃ S : Finset (Fin I.G.arcs.length), A I.enc = encSet S ∧
          IsIdentifying (I.G.toDigraph.Xpath I.s I.t) S ∧
          (n₀ ≤ I.G.arcs.length →
            ∀ S' : Finset (Fin I.G.arcs.length), IsIdentifying (I.G.toDigraph.Xpath I.s I.t) S' →
              (S.card : ℝ) ≤ c * (I.G.arcs.length : ℝ) ^ (1 - ε) * S'.card)) := by sorry

end IdentifyControl
