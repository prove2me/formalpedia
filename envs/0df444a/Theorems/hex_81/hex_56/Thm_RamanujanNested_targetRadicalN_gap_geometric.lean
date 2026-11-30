-- Prove2me | Theorems.hex_81.hex_56.Thm_RamanujanNested_targetRadicalN_gap_geometric
-- name    : RamanujanNested.targetRadicalN_gap_geometric
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:57:02.513061+00:00
-- url     : https://prove2.me/theorems/81563abc-f2c2-47db-975d-c401e4fad855
-- title:
--   Ramanujan Nested: target Radical N gap geometric
-- statement:
--   **The geometric error bound**, by induction on `d`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/TargetRadicalNthRoot.lean#L153-L173
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/TargetRadicalNthRoot.lean#L153-L173

module
public import Definitions.hex_06.hex_a5.Def_RamanujanNested_TargetRadical
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_db.hex_11.Def_RamanujanNested_TargetRadicalNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.targetRadicalN_gap_geometric {n : ℕ} (hn : 2 ≤ n) {t T : ℝ} (ht : 1 ≤ t) (hT0 : 0 ≤ T)
    (hTt : T ≤ t) :
    ∀ d : ℕ, t - rollUpN n (fun _ => targetCoeffN n t) T d ≤
      (targetCoeffN n t / t ^ (n - 1)) ^ d * (t - T) := by sorry
