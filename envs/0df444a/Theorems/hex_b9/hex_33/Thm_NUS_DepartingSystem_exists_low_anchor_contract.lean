-- Prove2me | Theorems.hex_b9.hex_33.Thm_NUS_DepartingSystem_exists_low_anchor_contract
-- name    : NUS.DepartingSystem.exists_low_anchor_contract
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:27:44.625003+00:00
-- url     : https://prove2.me/theorems/b9339b31-487e-4bfc-bf43-a9e0d7e92992
-- title:
--   Departing System: exists low anchor contract
-- statement:
--   The first branch of the round dichotomy.  A nondirect anchor with fewer than
--   `m/8` easy labels and fewer than `m/8` proper types already yields a contraction by
--   a factor `2/3`, with no sampling or promotion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L3664-L3690
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L3664-L3690

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.DepartingSystem.exists_low_anchor_contract {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) {M : ℤ} (hM : st.CoreBound M)
    (D : DepartingSystem P st.blocks) (i : V) (hnd : ¬D.IsDirectAnchor i)
    (heasy : 8 * (D.easyLabels i).card < Fintype.card V)
    (htypes : 8 * (D.properTypes i).card < Fintype.card V)
    (hm : 12 ≤ Fintype.card V) :
    ∃ plan : ForestPivotPlan st (8 * M),
      3 * Fintype.card plan.Roots ≤ 2 * Fintype.card V ∧
      plan.contract.CoreBound (25 * M) := by sorry
