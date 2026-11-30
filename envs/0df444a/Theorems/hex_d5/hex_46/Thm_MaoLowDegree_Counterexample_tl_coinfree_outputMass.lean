-- Prove2me | Theorems.hex_d5.hex_46.Thm_MaoLowDegree_Counterexample_tl_coinfree_outputMass
-- name    : MaoLowDegree.Counterexample.tl_coinfree_outputMass
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:18:24.841402+00:00
-- url     : https://prove2.me/theorems/d5462473-a1f6-4af9-9987-1f60bda28595
-- title:
--   Output mass of a deterministic halting program
-- statement:
--   Let $A$ be a bit program without coin instructions. If, with the all-false coin stream, $A$ has halted by time $t$ with output $o$, then for every list `out` the output mass of $A$ is $1$ if `out` $=o$ and $0$ otherwise.
--
--   Without coins the run does not depend on the random stream, so exactly one first-halting cylinder carries all the probability.
-- source:
--   Mao, The Polynomial-Time Low-Degree Conjecture is False, STOC 2027 submission #509, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/509.pdf, p.5 (deterministic test)

import Definitions.hex_14.hex_eb.Def_MaoLowDegree_TL_Spec
import Definitions.hex_6f.hex_04.Def_MaoLowDegree_TL_DSL

open Classical Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace MaoLowDegree.Counterexample

theorem tl_coinfree_outputMass (A : BitProgram) (hA : HasNoCoins A) (n : ℕ)
    (input advice : List Bool) (t : ℕ) (o : List Bool)
    (hhalt : (runBits A n input advice (fun _ => false) t).halted = true)
    (hout : (runBits A n input advice (fun _ => false) t).output = o) (out : List Bool) :
    outputMass A n input advice out = if out = o then 1 else 0 := by sorry

end MaoLowDegree.Counterexample
