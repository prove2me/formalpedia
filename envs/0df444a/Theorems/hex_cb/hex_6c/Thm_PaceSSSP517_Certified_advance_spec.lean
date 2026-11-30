-- Prove2me | Theorems.hex_cb.hex_6c.Thm_PaceSSSP517_Certified_advance_spec
-- name    : PaceSSSP517.Certified.advance_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:34:08.541661+00:00
-- url     : https://prove2.me/theorems/cb6cd928-0d43-4dc1-8612-86c80aea0bbd
-- title:
--   One PACE round in closed form
-- statement:
--   Closed form of one round of PACE (Algorithm 1, lines 3–6).
--
--   Fix a pre-round state $a$ (past round records, total weight $Q^{(r)}$ and sampling rate $s_r$) and a sample $F$. Let $K=H\cup P_{r-1}\cup(F\cap E)$ be the round graph, $d=d_r$ its exact local profile, $B_r$ the set of edges of $E$ violated by $d$, $W_r=\sum_{e\in B_r}q^{(r)}_e$ the violating weight, $\rho_r=W_r/Q^{(r)}$, and $r$ the one-based index of the new round. Then one step of the algorithm appends exactly one round record $t$ and
--
--   1. the record stores the sample $F\cap E$, the profile $d$ and the parent tree of $K$;
--   2. the round is **bulk** iff $|B_r|\le s/2$, where $s$ is the budget; in that case the stored violators are exactly $B_r$, $\mu_r=1$, $c_r=0$, and otherwise no violators are stored, $\mu_r$ is the adaptive multiplier of equation (1) and $c_r=(\mu_r-1)\rho_r$;
--   3. the new state has total weight $(1+c_r)Q^{(r)}$ and sampling rate $s-|B_r|$ after a bulk round, $s$ otherwise;
--   4. the record's stop flag holds iff $$W_r=0\quad\text{or}\quad \kappa_S\le\varepsilon\ \text{for some nonempty suffix } S=\{r-L+1,\dots,r\}.$$
--
--   This identifies the streaming fold of Pass B (counter, weight accumulator, threshold-limited buffer and suffix maxima) with the mathematical quantities used in the analysis.
-- source:
--   Sarwan Ali, Adaptive Steps and Certificates for Semi-Streaming Shortest Paths, STOC 2027 submission #517, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/517.pdf, p. 6, Algorithm 1 lines 3–6 and equation (1), p. 5

import Definitions.hex_72.hex_80.Def_PaceSSSP517_Certified_Resources

set_option autoImplicit false
open scoped ENNReal NNReal

namespace PaceSSSP517.Certified

theorem advance_spec {n : ℕ} (G : WeightedGraph n) (H : Finset (Edge n)) (s₀ : Fin n)
    (k : ℕ) (ε : ℝ) (a : State n) (F : Finset (Edge n)) :
    let K := roundGraph G H a F
    let d := localProfile G K s₀
    let B := violators G d
    let W := violatingWeight G a d
    let r := a.rounds.length + 1
    ∃ t : Round n,
      advance G H s₀ k ε a F = ⟨a.rounds ++ [t], (1 + t.c) * a.Q,
        if t.bulk then budget n k ε - B.card else budget n k ε⟩ ∧
      t.sample = F ∩ G.edges ∧ t.d = d ∧ t.tree = shortestTree G K s₀ ∧
      (t.bulk = true ↔ (B.card : ℝ) ≤ budget n k ε / 2) ∧
      t.bulkPins = (if t.bulk then B else ∅) ∧
      t.mu = (if t.bulk then 1 else multiplier n k r ε (W / a.Q)) ∧
      t.c = (if t.bulk then 0 else (t.mu - 1) * (W / a.Q)) ∧
      (t.stopping = true ↔ (W = 0 ∨ ∃ S ∈ suffixes r, kappa G (a.rounds ++ [t]) S ≤ ε)) := by sorry

end PaceSSSP517.Certified
