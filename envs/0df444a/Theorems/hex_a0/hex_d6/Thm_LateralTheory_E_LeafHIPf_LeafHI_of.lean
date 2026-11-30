-- Prove2me | Theorems.hex_a0.hex_d6.Thm_LateralTheory_E_LeafHIPf_LeafHI_of
-- name    : LateralTheory.E.LeafHIPf.LeafHI_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:31:36.407667+00:00
-- url     : https://prove2.me/theorems/a0d6b1bf-ef7d-50c6-aa27-097611e1b75f
-- title:
--   Leaf HIPf: Leaf HI of
-- statement:
--   The Leaf HIPf construction uses the Leaf HI of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafHIPf.lean#L64-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafHIPf.lean#L64-L69

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_09.hex_fe.Def_Development_EtaleCohomology_EtaleSheaves_LeafHIPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafHIPf

theorem LateralTheory.E.LeafHIPf.LeafHI_of : LateralTheory.E.t_E6Cut.LeafHI := by sorry
