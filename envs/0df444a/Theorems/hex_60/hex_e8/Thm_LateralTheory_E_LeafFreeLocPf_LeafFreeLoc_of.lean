-- Prove2me | Theorems.hex_60.hex_e8.Thm_LateralTheory_E_LeafFreeLocPf_LeafFreeLoc_of
-- name    : LateralTheory.E.LeafFreeLocPf.LeafFreeLoc_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:55:02.39882+00:00
-- url     : https://prove2.me/theorems/60e85a07-0c04-5af5-9841-8f117bd7f3bd
-- title:
--   Leaf Free Loc Pf: Leaf Free Loc of
-- statement:
--   The Leaf Free Loc Pf construction uses the Leaf Free Loc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafFreeLocPf.lean#L73-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafFreeLocPf.lean#L73-L162

import Definitions.hex_60.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_LeafSqPf
import Definitions.hex_cb.hex_15.Def_Development_EtaleCohomology_EtaleSheaves_LeafFreeLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut LateralTheory.E.LeafSqPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafFreeLocPf

theorem LateralTheory.E.LeafFreeLocPf.LeafFreeLoc_of (_hRel : LeafRel) : LeafFreeLoc := by sorry
