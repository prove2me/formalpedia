-- Prove2me | Theorems.hex_bc.hex_73.Thm_V7_Stage8Main_reportCalls_bound
-- name    : V7.Stage8Main.reportCalls_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:52:54.987096+00:00
-- url     : https://prove2.me/theorems/bc733223-c0cb-5b9f-809e-7503aff52787
-- title:
--   Stage8 Main: report Calls bound
-- statement:
--   The Stage8 Main construction uses the report Calls bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/Accounting.lean#L87-L175
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/Accounting.lean#L87-L175

import Definitions.hex_2d.hex_7b.Def_V7_Proofs_Stage8Main_History
import Definitions.hex_3a.hex_55.Def_V7_Proofs_Stage8Main_Accounting
set_option autoImplicit true
open V7 V7.Stage8Main
open scoped BigOperators

theorem V7.Stage8Main.reportCalls_bound (data : RuntimeData d)
    (inst : PositiveInstance data.input.p d data.input.x0)
    (hcached : data.cached.observation = inst.oracle.observe data.input.x0)
    (hlarge : data.input.eps < lpNorm (conjugateExponent data.input.p)
      (inst.oracle.gradient data.input.x0))
    (hMaBound : data.Ma < 2 * inst.L)
    (hDaBound : data.G / data.Ma ≤ 2 * inst.R)
    {finish : RuntimeFinish d} (hinv : FinishInvariant data inst finish) :
    (((finish.reports.map (fun report => report.calls)).sum : ℕ) : ℝ) ≤
      runtimeCoefficient data * selectedAmort data.input.p data.hp *
        conditionBar inst data.input.eps ^ localCostExponent data.input.p := by sorry
