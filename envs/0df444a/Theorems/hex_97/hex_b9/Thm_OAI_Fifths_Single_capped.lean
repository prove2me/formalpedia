-- Prove2me | Theorems.hex_97.hex_b9.Thm_OAI_Fifths_Single_capped
-- name    : OAI.Fifths.Single.capped
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T17:41:19.381745+00:00
-- url     : https://prove2.me/theorems/97b90ff9-582a-5546-aba7-f33dc14408c6
-- title:
--   Theorem 1 (supplied time cap) — the capped outcome of a one-writable-tape machine in T^(2/5) polylog work space
-- statement:
--   OpenAI, p. 2: “**Theorem 1.** Fix a deterministic machine with one writable tape and head, a fixed number of read-only input heads, unit movement and fixed origins for all heads, cap-independent symbol functions, and a fixed accessor as above. For every public input $x$ and supplied binary cap $T \ge 2$ for which the access condition holds, its finite-control and halting outcome by time $T$ can be computed deterministically in $\widetilde{O}(T^{2/5})$ work-space bits, excluding storage for the read-only input. Simulation time is unrestricted, and the final writable tape need not be materialized.”
--
--   The statement, `OAI.Fifths.Single.capped`, in the vocabulary of the bundle `Def_OneTapeSpace`: let `X` be a finite input alphabet, `M` a one-writable-tape machine (`Single X`), `A` an accessor machine for `M`, and $p, q \ge 1$ real numbers. Then there are a simulator machine `N` with one binary argument and output set the pairs (state of `M`, halting flag), a natural number $e$ and a real $c > 0$ such that for every input word $x$ and every $T \ge 2$ for which `Single.Access` (for `M`, `A`, `p`, `q`, `x`, `T`) holds, `N`, run on $x$ with the binary word of $T$ as its argument, halts with the outcome `Single.outcome` of `M` on `x` at time `T` within $b$ work-space bits for some natural number
--   $$b \le c \cdot T^{2/5} \cdot (\log_2(T+2))^{e}.$$
--   The machine `N`, the exponent $e$ and the constant $c$ are chosen before $x$ and $T$, and may depend on `M`, `A`, $p$ and $q$. No time bound is imposed on `N`.
--
--   *Formalization note.* The paper's accessor and constants $C_0, C_1 \ge 1$ are `A` and $p, q$. The machine model of the bundle fixes details that the paper leaves open, and relaxes one: all heads of `M` share one alphabet and each tag has its own symbol function, with no requirement that tags of heads on the same tape agree (this is more general than tags referring to one underlying tape); the accessor receives $T$, a code for the tag, the sign and the magnitude of the coordinate on read-only binary tapes that are not charged to space; the numbering of the tags is an unspecified bijection; logarithms are to base $2$. The work space of a machine is counted as the cells of an interval containing each work head throughout the run, times the bits needed for one symbol of that tape's alphabet. The outcome after at most $T$ steps is the state and halting flag after exactly $T$ steps, which is the same because halting states are absorbing. The public input alphabet is assumed finite.
-- source:
--   OpenAI, Simulating One-Tape Time in Two-Fifths-Power Space, OpenAI Math Release preprint, September 25, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Simulating-One-Tape-Time-in-Two-Fifths-Power-Space-September-25-2026/article.pdf, p. 2, Theorem 1, time-capped clause; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/OneTapeSpace.lean (result family 137), Apache License 2.0

import Definitions.hex_ac.hex_35.Def_OneTapeSpace

namespace OAI.Fifths.Single
open Entry Cost
variable {X : Type} (M : Single X)

theorem capped [Fintype X] (A : M.Sym) (p q : ℝ) (hp : 1 ≤ p) (_hq : 1 ≤ q) :
    ∃ (N : TM X Unit M.Outcome) (e : ℕ) (c : ℝ), 0 < c ∧
      ∀ (x : List X) (T : ℕ), 2 ≤ T → M.Access A p q x T →
        ∃ b : ℕ, N.Within (binaryIn x (fun _ => T)) (M.outcome x T) b ∧
          (b:ℝ) ≤ c*(T:ℝ)^exponent*(Log T)^e := by
  sorry

end OAI.Fifths.Single
