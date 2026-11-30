-- Prove2me | Theorems.hex_b7.hex_49.Thm_MegiddoLP_LL_compile_correct
-- name    : MegiddoLP.LL.compile_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:44:20.57525+00:00
-- url     : https://prove2.me/theorems/b74994eb-a1ab-57c9-8edd-7f27d08be44f
-- title:
--   Correctness and linear overhead of the list-language compiler
-- statement:
--   Let $P$ be a well-formed program of the list language of `Definitions.Def_MegiddoLP_LL`, for row width $W>0$ and $V$ list variables. Then there is a constant $M$, depending only on $(W,V,P)$, such that for every input memory $\mathrm{inp}:\mathbb Z\to\mathbb R$ the following holds: whenever $P$, started from the empty environment, terminates with final environment $E'$ and abstract cost $c$ (the relation `LExec inp P Env.init E' c`), the compiled machine program `mainProgram W V P` run on memory $\mathrm{inp}$ halts within
--
--   $$M\,(c+1)$$
--
--   steps, and it accepts exactly when scalar variable $0$ of $E'$ is positive.
--
--   This is the compiler-correctness half of the machine-level form of Megiddo's theorem: it transfers any cost bound proved for a list-language program (e.g. linear in the number of constraints) to the real pointer machine with only a constant-factor overhead.
-- source:
--   N. Megiddo, Linear programming in linear time when the dimension is fixed, J. ACM 31(1):114-127, 1984, https://doi.org/10.1145/2422.322418, Abstract p. 114 and §5 p. 126 (machine-level form of the main result).

import Definitions.hex_6b.hex_04.Def_MegiddoLP_LL

namespace MegiddoLP.LL

theorem compile_correct (W V : ℕ) (P : OS) (hW : 0 < W) (hwf : P.wf W V) :
    ∃ M : ℕ, ∀ (inp : ℤ → ℝ) (E' : Env) (c : ℕ), LExec inp P Env.init E' c →
      SmaleNinth.RAMDecidesInTime (mainProgram W V P) inp (M * (c + 1)) (decide (0 < E'.sc 0)) := by sorry

end MegiddoLP.LL
