-- Prove2me | Theorems.hex_90.hex_b7.Thm_LateralTheory_E_LeafBdryPf_withBot_lt_of_add_one_le
-- name    : LateralTheory.E.LeafBdryPf.withBot_lt_of_add_one_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:36:22.905919+00:00
-- url     : https://prove2.me/theorems/90b75299-d652-5c2a-817b-9bdc70d20199
-- title:
--   Leaf Bdry Pf: with Bot lt of add one le
-- statement:
--   The Leaf Bdry Pf construction uses the with Bot lt of add one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafBdryPf.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafBdryPf.lean#L13-L25

import Definitions.hex_e8.hex_82.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeoCut
import Definitions.hex_3e.hex_c5.Def_Development_EtaleCohomology_EtaleSheaves_LeafBdryPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Set Order TopologicalSpace Topology
open LateralTheory LateralTheory.E LateralTheory.E.LeafBdryPf

theorem LateralTheory.E.LeafBdryPf.withBot_lt_of_add_one_le {a b : WithBot ℕ∞} (h : a + 1 ≤ b) (hb : b < ⊤) (ha : a ≠ ⊥) : a < b := by sorry
