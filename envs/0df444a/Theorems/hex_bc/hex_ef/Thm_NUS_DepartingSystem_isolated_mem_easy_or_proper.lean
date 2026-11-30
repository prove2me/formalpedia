-- Prove2me | Theorems.hex_bc.hex_ef.Thm_NUS_DepartingSystem_isolated_mem_easy_or_proper
-- name    : NUS.DepartingSystem.isolated_mem_easy_or_proper
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:26:52.679213+00:00
-- url     : https://prove2.me/theorems/bcef6a61-84c2-43b7-acf6-e1ca99925c72
-- title:
--   Departing System: isolated mem easy or proper
-- statement:
--   Relative to a nondirect anchor, every other isolated label is easy or proper.
--   The two immediate-cancellation alternatives would instead cover the label or make
--   the anchor direct.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2501-L2531
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2501-L2531

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.DepartingSystem.isolated_mem_easy_or_proper {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) {M : ℤ} (hM : st.CoreBound M)
    (D : DepartingSystem P st.blocks) (i : V) (hnd : ¬D.IsDirectAnchor i)
    (j : OtherLabel i) (hjiso : j.1 ∈ st.isolatedLive (8 * M)) :
    j ∈ D.easyLabels i ∨ j ∈ D.properLabels i := by sorry
