-- Prove2me | Theorems.hex_7a.hex_f8.Thm_LateralTheory_E_LeafUnitActPf_LeafUnitAct_of
-- name    : LateralTheory.E.LeafUnitActPf.LeafUnitAct_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:52:40.951843+00:00
-- url     : https://prove2.me/theorems/7af8af37-56be-4f31-b187-e0d70e65d2e0
-- title:
--   Leaf Unit Act Pf: Leaf Unit Act of
-- statement:
--   The Leaf Unit Act Pf construction uses the Leaf Unit Act of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitActPf.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitActPf.lean#L17-L21

import Definitions.hex_30.hex_6c.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitPairGPf
import Definitions.hex_1c.hex_b5.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitActPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafUnitActPf
open LateralTheory.E.CupProductRingLaws LateralTheory.E.LeafUnitPairGPf

theorem LateralTheory.E.LeafUnitActPf.LeafUnitAct_of (h : LeafActSheaf) : LeafUnitAct := by sorry
