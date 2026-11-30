-- Prove2me | Theorems.hex_b1.hex_8b.Thm_StudentTeacher976_Adaptivity_oracle_run_head_and_space_envelope
-- name    : StudentTeacher976.Adaptivity.oracle_run_head_and_space_envelope
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T10:09:39.362967+00:00
-- url     : https://prove2.me/theorems/b18b0c41-5fb7-55d2-aec6-b671637a0a0e
-- title:
--   Actual head envelopes and linear visited-space growth
-- statement:
--   Let $M$ be the published finite transition-table oracle machine, $O$ any Boolean oracle, $x$ an input of length $n$, and $t$ the elapsed number of transitions. Both current heads and recorded visited intervals obey the following envelopes: the work head lies between $-t$ and $n+t$, its recorded left endpoint is at least $-t$ and right endpoint at most $n+t$; the query head lies between $-t$ and $t$, with its recorded endpoints bounded by the same extremes. Moreover the actual recorded total space, including the query tape, satisfies
--
--   $$\operatorname{space}(M^O(x,t))\le n+2t+2.$$
--
--   The model initially records the work interval $[0,n]$ and query interval $[0,0]$, accounting for the constant two. Every ordinary step can extend each visited interval by at most one cell; oracle and halting steps leave them unchanged. These unconditional run bounds support finite configuration encodings, clocked oracle computation and output-length estimates.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 and Section3.1 pp20–22 (polynomial-clock oracle computations). Operational supporting lemma for the published QAdvFew.PoQOracle.OTM definitions init, step, runCfg and space: both finite transition-table head moves have magnitude at most one, visited intervals update by min/max, and query steps preserve both tapes and intervals.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.oracle_run_head_and_space_envelope (M : OTM) (O : Oracle) (x : Word) (t : ℕ) :
    let c := M.runCfg O x t;
    -(t : ℤ) ≤ c.wh ∧ c.wh ≤ (x.length : ℤ)+t ∧
    -(t : ℤ) ≤ c.wlo ∧ c.whi ≤ (x.length : ℤ)+t ∧
    -(t : ℤ) ≤ c.qh ∧ c.qh ≤ (t : ℤ) ∧
    -(t : ℤ) ≤ c.qlo ∧ c.qhi ≤ (t : ℤ) ∧
    M.space O x t ≤ x.length+2*t+2 := by sorry
