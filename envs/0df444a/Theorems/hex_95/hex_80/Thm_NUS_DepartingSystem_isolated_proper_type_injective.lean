-- Prove2me | Theorems.hex_95.hex_80.Thm_NUS_DepartingSystem_isolated_proper_type_injective
-- name    : NUS.DepartingSystem.isolated_proper_type_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:26:52.243061+00:00
-- url     : https://prove2.me/theorems/95802103-a184-4269-aced-9f6d62cb4e7c
-- title:
--   Departing System: isolated proper type injective
-- statement:
--   Among isolated proper labels for one anchor, the proper type is injective: two
--   distinct labels of one type are joined by the proper-type star edge.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2552-L2566
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2552-L2566

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.DepartingSystem.isolated_proper_type_injective {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) {M : ℤ} (hM : st.CoreBound M)
    (D : DepartingSystem P st.blocks) (i : V) :
    Set.InjOn (fun j : OtherLabel i => D.liveType (anchorPair i j))
      {j | j ∈ D.properLabels i ∧ j.1 ∈ st.isolatedLive (8 * M)} := by sorry
