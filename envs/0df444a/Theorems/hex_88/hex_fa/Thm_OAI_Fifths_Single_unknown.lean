-- Prove2me | Theorems.hex_88.hex_fa.Thm_OAI_Fifths_Single_unknown
-- name    : OAI.Fifths.Single.unknown
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T17:40:47.345144+00:00
-- url     : https://prove2.me/theorems/88fa3bb7-9f6a-590a-93c7-f6e48ed7ffa2
-- title:
--   Theorem 1 (unknown running time) — the halting outcome in (t+2)^(2/5) polylog work space
-- statement:
--   OpenAI, p. 2, Theorem 1: “Fix a deterministic machine with one writable tape and head, a fixed number of read-only input heads, unit movement and fixed origins for all heads, cap-independent symbol functions, and a fixed accessor as above.” … “If the access condition holds for $(x, T)$ at every $T \ge 2$, and the machine halts on $x$ after $t$ steps without a supplied running time, its outcome can be computed in $\widetilde{O}((t+2)^{2/5})$ work-space bits.”
--
--   The statement, `OAI.Fifths.Single.unknown`, in the vocabulary of the bundle `Def_OneTapeSpace`: let `X` be a finite input alphabet, `M` a one-writable-tape machine (`Single X`), `A` an accessor machine for `M`, and $p, q \ge 1$ real numbers. Then there are a simulator machine `N` with no argument words and output set the pairs (state of `M`, halting flag), a natural number $e$ and a real $c > 0$ such that for every input word $x$ for which `Single.Access` (for `M`, `A`, `p`, `q`, `x`, `T`) holds at every $T \ge 2$, and every natural number $t$ at which `M` is in a halting state on $x$, `N`, run on $x$ alone, halts with the outcome `Single.outcome` of `M` on `x` at time `t` within $b$ work-space bits for some natural number
--   $$b \le c \cdot (t+2)^{2/5} \cdot (\log_2(t+2))^{e}.$$
--   The machine `N`, the exponent $e$ and the constant $c$ are chosen before $x$ and $t$, and may depend on `M`, `A`, $p$ and $q$. Nothing is asserted about `N` on inputs on which `M` does not halt, and no time bound is imposed on `N`.
--
--   *Formalization note.* The paper's “halts on $x$ after $t$ steps” is read as: the state of `M` on $x$ at time $t$ is halting. Since halting states are absorbing, the condition holds for every $t$ at or after the first halting time, and all of them give the same outcome. The machine model of the bundle fixes details that the paper leaves open, and relaxes one: all heads of `M` share one alphabet and each tag has its own symbol function, with no requirement that tags of heads on the same tape agree (this is more general than tags referring to one underlying tape); the accessor receives $T$, a code for the tag, the sign and the magnitude of the coordinate on read-only binary tapes that are not charged to space; the numbering of the tags is an unspecified bijection; logarithms are to base $2$. The work space of a machine is counted as the cells of an interval containing each work head throughout the run, times the bits needed for one symbol of that tape's alphabet. The public input alphabet is assumed finite.
-- source:
--   OpenAI, Simulating One-Tape Time in Two-Fifths-Power Space, OpenAI Math Release preprint, September 25, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Simulating-One-Tape-Time-in-Two-Fifths-Power-Space-September-25-2026/article.pdf, p. 2, Theorem 1, unknown-running-time clause; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/OneTapeSpace.lean (result family 137), Apache License 2.0

import Definitions.hex_ac.hex_35.Def_OneTapeSpace

namespace OAI.Fifths.Single
open Entry Cost
variable {X : Type} (M : Single X)

theorem unknown [Fintype X] (A : M.Sym) (p q : ℝ) (hp : 1 ≤ p) (_hq : 1 ≤ q) :
    ∃ (N : TM X Empty M.Outcome) (e : ℕ) (c : ℝ), 0 < c ∧
      ∀ (x : List X), (∀ T, 2 ≤ T → M.Access A p q x T) →
        ∀ (t : ℕ), (M.outcome x t).2 = true →
          ∃ b, N.Within (files x) (M.outcome x t) b ∧
            (b:ℝ) ≤ c*((t:ℝ)+2)^exponent*(Log t)^e := by
  sorry

end OAI.Fifths.Single
