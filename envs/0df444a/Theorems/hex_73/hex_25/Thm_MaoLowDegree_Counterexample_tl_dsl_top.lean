-- Prove2me | Theorems.hex_73.hex_25.Thm_MaoLowDegree_Counterexample_tl_dsl_top
-- name    : MaoLowDegree.Counterexample.tl_dsl_top
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:17:37.510222+00:00
-- url     : https://prove2.me/theorems/7325e854-ba5b-47bc-a97b-e10669cffede
-- title:
--   Top-level simulation: compiled program halts with the computed output
-- statement:
--   Let $p$ be a well-formed structured program and let `mkProgram q p` be its compilation followed by `halt`. If $p$, started at time $0$ in the initial data state, finishes at time $t'$ in state $d'$, then the bit program has not halted at any time $k\le t'$, has halted at time $t'+1$, and its output at time $t'+1$ is the output list of $d'$.
--
--   Thus halting time and output of the compiled program are read off from the big-step semantics; this is how the running time $O(n^2)$ and the output of the rank test are certified.
-- source:
--   Mao, The Polynomial-Time Low-Degree Conjecture is False, STOC 2027 submission #509, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/509.pdf, pp.14-15

import Definitions.hex_14.hex_eb.Def_MaoLowDegree_TL_Spec
import Definitions.hex_6f.hex_04.Def_MaoLowDegree_TL_DSL

open Classical Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace MaoLowDegree.Counterexample

theorem tl_dsl_top (q : ℕ) (p : DSL.Stmt) (hwf : p.WF) (n : ℕ) (input advice : List Bool)
    (coins : ℕ → Bool) (t' : ℕ) (d' : DSL.DState)
    (h : DSL.Exec (DSL.modQ q n) input advice coins p 0 DSL.DState.init t' d') :
    (runBits (DSL.mkProgram q p) n input advice coins (t' + 1)).halted = true ∧
    (runBits (DSL.mkProgram q p) n input advice coins (t' + 1)).output = d'.output ∧
    ∀ k ≤ t', (runBits (DSL.mkProgram q p) n input advice coins k).halted = false := by sorry

end MaoLowDegree.Counterexample
