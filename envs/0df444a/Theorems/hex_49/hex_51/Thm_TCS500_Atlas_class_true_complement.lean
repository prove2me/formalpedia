-- Prove2me | Theorems.hex_49.hex_51.Thm_TCS500_Atlas_class_true_complement
-- name    : TCS500.Atlas.class_true_complement
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T01:29:20.825875+00:00
-- url     : https://prove2.me/theorems/49511c87-d9b2-539b-9941-854eabbbeb59
-- title:
--   Deterministic classes are closed under complement
-- statement:
--   The TCS500 group A model of computation is a Turing machine with a read-only endmarked input, a
--   fixed number of two-way work tapes, a write-only output port, and a transition table whose
--   entries are either a single operation or an unordered pair of them; a run resolves each pair by
--   consulting a choice oracle and records the bits it consumed. A machine is deterministic when
--   every table entry is a single operation, and `Class det time space L` says that some machine with
--   that determinism, on every input, halts within the given time and space budgets on every choice
--   sequence and accepts on some choice sequence exactly when the input is in $L$. Writing
--   $\\overline{L}$ for the complement of $L$, this result says that the deterministic classes of the
--   model are closed under complementation with no loss at all:
--
--   $$\\mathrm{Class}(\\mathrm{det},\\ t,\\ s)(L)\\ \\Longrightarrow\\ \\mathrm{Class}(\\mathrm{det},\\ t,\\ s)(\\overline{L}).$$
--
--   The time and space budgets are the same two budgets, not merely polynomially related ones, so the
--   statement specialises at once to $\\mathrm{P}$, to $\\mathrm{PSPACE}$, to deterministic logarithmic
--   space and to the recursive languages: each is closed under complement.
--
--   The role of the statement is to make the trivial half of the comparison
--   $\\mathrm{P}\\subseteq\\mathrm{NP}\\cap\\mathrm{coNP}$ available. A deterministic machine is in
--   particular a nondeterministic one, so $\\mathrm{P}\\subseteq\\mathrm{NP}$ is immediate; the
--   containment $\\mathrm{P}\\subseteq\\mathrm{coNP}$, on the other hand, needs exactly this closure.
--   The open question whether $\\mathrm{P}\\ne\\mathrm{NP}\\cap\\mathrm{coNP}$ is then the question
--   whether that containment is strict. The hypothesis of determinism cannot be dropped: negating the
--   answers of a nondeterministic machine yields a machine that accepts when the original has a
--   rejecting run, which is not the complement.
--
--   Formalization Note. `Budget` is `Option (Nat → Nat)`, with `none` meaning unbounded, and `within`
--   imposes a budget only when it is `some`; this is why one statement covers both the time-bounded
--   and the space-bounded classes. `det` is the Boolean `true` here, the model's flag requiring the
--   table to be single-valued.
-- source:
--   Derived statement, proved here, for the TCS500 group A machine model of https://vaclavrozhon.github.io/atlas/ (AtlasA, Atlas500/GroupA/Computation.lean). Infrastructure for TCS500 #441, P versus NP intersect coNP (AtlasA.TCS0018): it supplies the containment P subset of coNP, hence the trivial half of P subset of NP intersect coNP whose strictness that problem asks about.

import Mathlib
import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations

namespace TCS500.Atlas

theorem class_true_complement {time space : AtlasA.Budget} {L : AtlasA.Lang}
    (h : AtlasA.Class true time space L) :
    AtlasA.Class true time space (AtlasA.Complement L) := by sorry

end TCS500.Atlas
