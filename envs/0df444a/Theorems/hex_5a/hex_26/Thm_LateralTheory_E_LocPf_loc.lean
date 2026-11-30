-- Prove2me | Theorems.hex_5a.hex_26.Thm_LateralTheory_E_LocPf_loc
-- name    : LateralTheory.E.LocPf.loc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:05:07.306787+00:00
-- url     : https://prove2.me/theorems/5a2629ab-ff4b-52dd-9768-a3c47a0eb239
-- title:
--   Loc Pf: loc
-- statement:
--   The Loc Pf construction uses the loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AicOfIsLocalization.lean#L71-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AicOfIsLocalization.lean#L71-L109

import Definitions.hex_a3.hex_9a.Def_Development_EtaleCohomology_EtaleSheaves_NormACPf
import Definitions.hex_d2.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_AicOfIsLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Polynomial Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LocPf

theorem LateralTheory.E.LocPf.loc : LateralTheory.E.NormACPf.Loc := by sorry
