-- Prove2me | Theorems.hex_a4.hex_dc.Thm_LateralTheory_E_LeafGlueDimPf_LeafGlueDim_of
-- name    : LateralTheory.E.LeafGlueDimPf.LeafGlueDim_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:36:58.077211+00:00
-- url     : https://prove2.me/theorems/a4dc46c2-e311-5bf7-95cc-cd86953bb0b8
-- title:
--   Leaf Glue Dim Pf: Leaf Glue Dim of
-- statement:
--   The Leaf Glue Dim Pf construction uses the Leaf Glue Dim of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueDimPf.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueDimPf.lean#L42-L47

import Definitions.hex_0a.hex_2c.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueProperPf
import Definitions.hex_0d.hex_09.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueDimPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 Order TopologicalSpace Topology
open LateralTheory LateralTheory.E LateralTheory.E.LeafGlueDimPf

theorem LateralTheory.E.LeafGlueDimPf.LeafGlueDim_of : LateralTheory.E.LeafGlueProperPf.LeafGlueDim := by sorry
