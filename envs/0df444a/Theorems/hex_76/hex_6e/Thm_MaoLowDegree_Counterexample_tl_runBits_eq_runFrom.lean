-- Prove2me | Theorems.hex_76.hex_6e.Thm_MaoLowDegree_Counterexample_tl_runBits_eq_runFrom
-- name    : MaoLowDegree.Counterexample.tl_runBits_eq_runFrom
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:17:50.46147+00:00
-- url     : https://prove2.me/theorems/766e7adc-b73c-4cc2-ace9-87b230324556
-- title:
--   Runs from the initial state agree with iterated steps
-- statement:
--   For every bit program $A$, input, advice, coin stream and time $t$, the state `runBits` after $t$ steps equals the state obtained by iterating `bitStep` $t$ times from the initial machine state at global time $0$, where the step taken at time $u$ uses coin $u$.
--
--   This identifies the mission's `runBits` (defined by recursion on the last step) with the forward iteration `runFrom` used by the simulation theorem.
-- source:
--   Mao, The Polynomial-Time Low-Degree Conjecture is False, STOC 2027 submission #509, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/509.pdf, pp.14-15

import Definitions.hex_14.hex_eb.Def_MaoLowDegree_TL_Spec
import Definitions.hex_6f.hex_04.Def_MaoLowDegree_TL_DSL

open Classical Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace MaoLowDegree.Counterexample

theorem tl_runBits_eq_runFrom (A : BitProgram) (n : ℕ) (input advice : List Bool)
    (coins : ℕ → Bool) (t : ℕ) :
    runBits A n input advice coins t = DSL.runFrom A n input advice coins 0 {} t := by sorry

end MaoLowDegree.Counterexample
