-- Prove2me | Theorems.hex_c9.hex_15.Thm_IntConeFPT_machine_of_polyTime
-- name    : IntConeFPT.machine_of_polyTime
-- status  : Proved
-- author  : @ohnesorgefelix
-- created : 2026-11-27T11:19:16.153801+00:00
-- url     : https://prove2.me/theorems/c915399e-ffca-45bd-ab96-afc891ca1a71
-- title:
--   Polynomial-time bit functions are computed by mission machines in time $(|w|+2)^{C}$
-- statement:
--   This is a transfer lemma between two machine models: a function that is polynomial-time computable on multi-tape Turing machines (in the sense of complexitylib, where such statements are proved compositionally with `fun_prop`) is computed by a machine of the mission's model, with a polynomial step bound on every input.
--
--   Words of the mission are written over the four-letter alphabet $\{0,1,2,3\}$. Write each letter $s$ as two bits, the high bit $[s\ge 2]$ followed by the low bit $[s \text{ odd}]$, and let $\mathrm{bits}(w)\in\{0,1\}^{2|w|}$ be the letter-by-letter image of a word $w$.
--
--   Let $F\colon\{0,1\}^*\to\{0,1\}^*$ be computable in polynomial time by a multi-tape Turing machine, with bit strings encoded as themselves. Then there are a constant $C$ and a machine $M$ such that for all words $w$ and $\mathrm{out}$ over $\{0,1,2,3\}$,
--
--   $$
--   F(\mathrm{bits}(w))=\mathrm{bits}(\mathrm{out})\quad\Longrightarrow\quad M \text{ on input } w \text{ halts with output } \mathrm{out} \text{ within } (|w|+2)^C \text{ steps}.
--   $$
--
--   The lemma lets every word-processing and arithmetic subroutine of the algorithm (parsing, rational arithmetic, rounding, merging) be specified as an ordinary function on bit strings and certified polynomial-time by composition, instead of by a hand-built machine. The hypothesis $F(\mathrm{bits}(w))=\mathrm{bits}(\mathrm{out})$ is only needed on the inputs one cares about, so it also serves promise problems.
--
--   **Formalization Note** The machine model of the conclusion is Mathlib's multi-stack `TM2` (`IntConeFPT.Machine`, `IntConeFPT.RunsWithin`); the hypothesis is `Turing.MultiTapeTM.ComputableInPolyTime` with the identity embedding of `List Bool` on both sides. The bound on the output length is not a hypothesis: it follows from the polynomial running time of $F$.
-- source:
--   Machine-model transfer (no paper statement): Jansen–Ohnesorge–Schumacher, A Constructive FPT Algorithm for Integer Cone Optimization with Convex Costs, arXiv:2609.31328 (preprint), Theorem 1, p.4 fixes no machine model ("can be solved deterministically in time ..."); the lemma combines Prove2Me theorem Turing.MultiTapeTM.computableInPolyTime_to_tm2 (84af254d-012e-4140-bcd5-cc8a87238151) with a re-coding of the alphabet Fin 4 as bit pairs.

import Mathlib
import Definitions.hex_10.hex_1d.Def_OnlineCRS_Combine_Sym
import Definitions.hex_7d.hex_b2.Def_IntConeFPT_Machine
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime

open OnlineCRS.Combine IntConeFPT

theorem IntConeFPT.machine_of_polyTime (F : List Bool → List Bool)
    (hF : Turing.MultiTapeTM.ComputableInPolyTime F
      (Function.Embedding.refl (List Bool)) (Function.Embedding.refl (List Bool))) :
    let bits := fun w : List Sym => w.flatMap fun s => [decide (2 ≤ s.1), decide (s.1 % 2 = 1)]
    ∃ C : ℕ, ∃ M : Machine, ∀ w out : List Sym, F (bits w) = bits out →
      RunsWithin M w out (((w.length : ℝ) + 2) ^ C) := by sorry
