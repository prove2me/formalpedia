-- Prove2me | Theorems.hex_99.hex_0d.Thm_NUS_CompressionState_exists_forestPivotPlan
-- name    : NUS.CompressionState.exists_forestPivotPlan
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:28:16.223055+00:00
-- url     : https://prove2.me/theorems/990d7bfb-6e8a-45fc-9e0a-5bafb917e7d9
-- title:
--   Compression State: exists forest Pivot Plan
-- statement:
--   Lemma 3.2 applied to the proof-relevant unit graph supplies both the quantitative
--   component bound and a leaf-to-root plan containing actual bounded lattice rows.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2663-L2705
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2663-L2705

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.CompressionState.exists_forestPivotPlan {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) (R : ℤ)
    [DecidableRel (st.unitGraph R).Adj] (f : ℕ)
    (hf : (Finset.univ.filter fun v : V =>
      ∀ w, ¬(st.unitGraph R).Adj (some v) w).card ≤ f) :
    ∃ F : SimpleGraph (Option V), F ≤ st.unitGraph R ∧ F.IsAcyclic ∧
      2 * Nat.card {c : F.ConnectedComponent // (none : Option V) ∉ c.supp} ≤
        Fintype.card V + f ∧
      ∃ plan : ForestPivotPlan st R,
        2 * Fintype.card {v : V // plan.parent v = none} ≤ Fintype.card V + f := by sorry
