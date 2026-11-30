-- Prove2me | Theorems.hex_a5.hex_f2.Thm_LateralTheory_E_LocACPf_idem_split
-- name    : LateralTheory.E.LocACPf.idem_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:01:17.242134+00:00
-- url     : https://prove2.me/theorems/a5f2a8d5-a491-59a1-a0fd-d4b9d54f89a8
-- title:
--   Loc ACPf: idem split
-- statement:
--   The Loc ACPf construction uses the idem split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocACPf.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocACPf.lean#L10-L11

import Definitions.hex_ec.hex_4d.Def_Development_EtaleCohomology_EtaleSheaves_CompCut
import Definitions.hex_1c.hex_94.Def_Development_EtaleCohomology_EtaleSheaves_LocACPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.BuildCut LateralTheory.E.CompCut
open LateralTheory LateralTheory.E LateralTheory.E.LocACPf
variable {W : Type} [CommRing W]

theorem LateralTheory.E.LocACPf.idem_split {e : W} (he : IsIdempotentElem e) : e * (1 - e) = 0 := by sorry
