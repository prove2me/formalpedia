-- Prove2me | Theorems.hex_97.hex_12.Thm_Kyprianou_Ch06_WorkerC_delayedContactFromApproximateClocks
-- name    : Kyprianou.Ch06.WorkerC.delayedContactFromApproximateClocks
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T17:01:05.16104+00:00
-- url     : https://prove2.me/theorems/9712a79b-156f-5034-bcc9-7f26134a638c
-- title:
--   Delayed maximum-contact time equals the limit of shrinking drawdown entrances
-- statement:
--   For a compact-bounded real path, the increasing supremum of delayed entrance times into shrinking open drawdown neighbourhoods equals the delayed maximum contact time when the finite stopped values satisfy the closed inequalities and converge to the stopped value at their limit.
-- source:
--   Kyprianou (2006), Definition 6.1, quasi-left-continuity argument for measurable contacts.

import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- A finite increasing limit of shrinking drawdown entrance clocks
is an actual contact, if the stopped path values converge. -/

theorem Kyprianou.Ch06.WorkerC.delayedContactFromApproximateClocks {Omega : Type} (X : NNReal → Omega → Real) (w : Omega)
    (a : NNReal) (T : Nat → WithTop NNReal)
    (hT : ∀ n, T n = sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t | a ≤ t ∧ -(1 / ((n : Real)+1)) < X t w-runningMaximum X t w}))
    (hBound : ∀ t : NNReal, BddAbove ((fun u => X u w) '' Icc 0 t))
    (hValue : ∀ n, T n ≠ ⊤ → -(1 / ((n : Real)+1)) ≤
      X ((T n).untopD 0) w-runningMaximum X ((T n).untopD 0) w)
    (hLim : (⨆ n, T n) ≠ ⊤ → Tendsto (fun n => X ((T n).untopD 0) w)
      atTop (𝓝 (X ((⨆ n,T n).untopD 0) w))) :
    let S := ⨆ n,T n
    S = sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t | a ≤ t ∧ X t w = runningMaximum X t w}) ∧
      (S ≠ ⊤ → a ≤ S.untopD 0 ∧ X (S.untopD 0) w = runningMaximum X (S.untopD 0) w) := by
  sorry
