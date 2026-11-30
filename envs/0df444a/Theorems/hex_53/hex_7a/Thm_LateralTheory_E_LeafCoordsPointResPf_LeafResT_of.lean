-- Prove2me | Theorems.hex_53.hex_7a.Thm_LateralTheory_E_LeafCoordsPointResPf_LeafResT_of
-- name    : LateralTheory.E.LeafCoordsPointResPf.LeafResT_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:01:36.549337+00:00
-- url     : https://prove2.me/theorems/537a1738-f640-4af1-8822-4f630185804d
-- title:
--   Leaf Coords Point Res Pf: Leaf Res T of
-- statement:
--   The Leaf Coords Point Res Pf construction uses the Leaf Res T of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointResPf.lean#L65-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointResPf.lean#L65-L70

import Definitions.hex_d7.hex_ca.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointPf
import Definitions.hex_d0.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPointResPf
open LateralTheory.E.LeafCoordsPf LateralTheory.E.LeafCoordsPointPf
open scoped TensorProduct

theorem LateralTheory.E.LeafCoordsPointResPf.LeafResT_of (hD : LeafResDimI) : LeafResT := by sorry
