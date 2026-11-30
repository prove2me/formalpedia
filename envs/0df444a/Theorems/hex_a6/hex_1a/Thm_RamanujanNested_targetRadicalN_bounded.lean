-- Prove2me | Theorems.hex_a6.hex_1a.Thm_RamanujanNested_targetRadicalN_bounded
-- name    : RamanujanNested.targetRadicalN_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:54:17.324007+00:00
-- url     : https://prove2.me/theorems/a61ae80e-c317-4073-a0c4-ae6e93b503a1
-- title:
--   Ramanujan Nested: target Radical N bounded
-- statement:
--   **Boundedness for the n-th-root target radical**, directly from
--   `NthRootChain.lean`'s `rollUpN_bounded`: every truncation of the
--   constant-`targetCoeffN n t`-radical lies in `[0,t]`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/TargetRadicalNthRoot.lean#L85-L93
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/TargetRadicalNthRoot.lean#L85-L93

module
public import Definitions.hex_06.hex_a5.Def_RamanujanNested_TargetRadical
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_db.hex_11.Def_RamanujanNested_TargetRadicalNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.targetRadicalN_bounded {n : ℕ} (hn : 2 ≤ n) {t T : ℝ} (ht : 1 ≤ t) (hT0 : 0 ≤ T)
    (hTt : T ≤ t) (d : ℕ) :
    0 ≤ rollUpN n (fun _ => targetCoeffN n t) T d ∧
      rollUpN n (fun _ => targetCoeffN n t) T d ≤ t := by sorry
