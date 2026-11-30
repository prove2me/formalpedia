-- Prove2me | Theorems.hex_4b.hex_a4.Thm_LateralTheory_E_LeafChartPf_LeafChart_of
-- name    : LateralTheory.E.LeafChartPf.LeafChart_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:32:57.06983+00:00
-- url     : https://prove2.me/theorems/4ba49cc3-edfe-40fa-b730-cbc99a73c810
-- title:
--   Leaf Chart Pf: Leaf Chart of
-- statement:
--   The Leaf Chart Pf construction uses the Leaf Chart of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafChartPf.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafChartPf.lean#L24-L34

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_5e.hex_f1.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LeafChartPf

theorem LateralTheory.E.LeafChartPf.LeafChart_of (hR : LateralTheory.E.t_E6Cut.LeafChartRing) (hA : LeafChartAff) (hW : LeafChartAway) :
    LateralTheory.E.t_E6Cut.LeafChart := by sorry
