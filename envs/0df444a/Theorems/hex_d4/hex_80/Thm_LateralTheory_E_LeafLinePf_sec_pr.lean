-- Prove2me | Theorems.hex_d4.hex_80.Thm_LateralTheory_E_LeafLinePf_sec_pr
-- name    : LateralTheory.E.LeafLinePf.sec_pr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:46:13.238195+00:00
-- url     : https://prove2.me/theorems/d4801abb-7a6e-5bff-a9a9-85494faddebd
-- title:
--   Leaf Line Pf: sec pr
-- statement:
--   The Leaf Line Pf construction uses the sec pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafLinePf.lean#L53-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafLinePf.lean#L53-L53

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_3e.hex_6e.Def_Development_EtaleCohomology_EtaleSheaves_LeafLinePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafLinePf

theorem LateralTheory.E.LeafLinePf.sec_pr : sec ≫ PGL.pr 1 = 𝟙 (ofCat (glCat 1)) := by sorry
