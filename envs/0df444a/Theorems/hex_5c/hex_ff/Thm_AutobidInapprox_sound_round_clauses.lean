-- Prove2me | Theorems.hex_5c.hex_ff.Thm_AutobidInapprox_sound_round_clauses
-- name    : AutobidInapprox.sound_round_clauses
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:22:42.37292+00:00
-- url     : https://prove2.me/theorems/5cff68f7-5ca0-5417-b7c3-953f89272b89
-- title:
--   Sound rounds satisfy at most $\mathrm{OPT}(\mathcal C)$ clauses
-- statement:
--   This is the soundness step in the proof of Theorem 4.5: in a sound round, the clauses that can earn revenue number at most $\mathrm{OPT}(\mathcal C)$.
--
--   Consider a CSP with variables $i\in V$, labels $\sigma\in L$ (with $L\neq\emptyset$), and clauses $C_c\subseteq V\times L$ indexed by a finite set. Its objective counts the clauses containing a pair $(i,z_i)$ for an assignment $z:V\to L$. Each pair $(i,\sigma)$ carries a multiplier $m_{i,\sigma}$.
--
--   Suppose the round is sound: for every variable $i$ and labels $\sigma\neq\sigma'$,
--   $$\min(m_{i,\sigma},m_{i,\sigma'})\le 1+\varepsilon,\qquad \varepsilon<1,$$
--   that is, the second highest multiplier of every variable is at most $1+\varepsilon$. Then there is an assignment $z$ with
--   $$\#\{c : \exists (i,\sigma)\in C_c,\ m_{i,\sigma}\ge 2\}\;\le\;\#\{c : \exists (i,\sigma)\in C_c,\ z_i=\sigma\}.$$
--   In particular, the number of clauses containing an activated label ($m\ge 2$) is at most $\mathrm{OPT}(\mathcal C)$.
--
--   Combined with Corollary 4.4 (most rounds are sound) and the per-round clause bound, this yields the revenue estimate $3\delta|\mathcal C|+\mathrm{OPT}(\mathcal C)$ in the proof of Theorem 4.5.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.5, p. 33 (the inequality following (16), using Corollary 4.4 with K = λM|Σ|/ε)

import Mathlib

noncomputable section
open Classical

namespace AutobidInapprox
/-- **Sound rounds satisfy at most `OPT(𝒞)` clauses** (arXiv:2602.09110v1, proof of Theorem 4.5,
p. 33). Label multipliers `m i σ` for variables `i` and labels `σ`; in a sound round the second
highest multiplier of every variable is at most `1 + ε < 2`, i.e. any two distinct labels of a
variable have a multiplier `≤ 1 + ε` between them. Then some assignment `z` of labels satisfies at
least as many clauses as there are clauses containing an activated label (multiplier `≥ 2`). -/
theorem sound_round_clauses {V L ι : Type} [Fintype ι] [Nonempty L] (cl : ι → Finset (V × L))
    (m : V → L → ℝ) (ε : ℝ) (hε : ε < 1)
    (hsound : ∀ i σ σ', σ ≠ σ' → min (m i σ) (m i σ') ≤ 1 + ε) :
    ∃ z : V → L, (Finset.univ.filter (fun c => ∃ p ∈ cl c, 2 ≤ m p.1 p.2)).card ≤
      (Finset.univ.filter (fun c => ∃ p ∈ cl c, z p.1 = p.2)).card := by sorry

end AutobidInapprox
