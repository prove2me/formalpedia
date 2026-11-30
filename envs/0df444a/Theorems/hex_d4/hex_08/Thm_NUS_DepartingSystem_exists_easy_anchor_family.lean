-- Prove2me | Theorems.hex_d4.hex_08.Thm_NUS_DepartingSystem_exists_easy_anchor_family
-- name    : NUS.DepartingSystem.exists_easy_anchor_family
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:26:19.563866+00:00
-- url     : https://prove2.me/theorems/d408ecdf-79ad-563c-8d9c-c4f3f936d840
-- title:
--   Departing System: exists easy anchor family
-- statement:
--   Easy labels of an anchor form a common-cut family whose hit selects an easy
--   label.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1923-L1949
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1923-L1949

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.DepartingSystem.exists_easy_anchor_family {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {V : Type*}
    [Fintype V] [DecidableEq V] {B : LiveBlocks n V}
    (D : DepartingSystem P B) (i : V) (h2 : 2 ≤ (D.easyLabels i).card) :
    ∃ F : Finset (Configuration V),
      F.card = (D.easyLabels i).card ∧
      Set.InjOn Configuration.j (F : Set (Configuration V)) ∧
      Set.InjOn Configuration.τ (F : Set (Configuration V)) ∧
      ∀ (T : Finset V) (c : Configuration V), c ∈ F → Hits T c →
        ∃ j : OtherLabel i, j ∈ D.easyLabels i ∧ j.1 ∈ T := by sorry
