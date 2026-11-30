-- Prove2me | Theorems.hex_7a.hex_0d.Thm_LateralTheory_E_ResBijPf_ResBij_of
-- name    : LateralTheory.E.ResBijPf.ResBij_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:53:57.315347+00:00
-- url     : https://prove2.me/theorems/7a0d481e-fc5e-5faa-a9f5-78142966de92
-- title:
--   Res Bij Pf: Res Bij of
-- statement:
--   The Res Bij Pf construction uses the Res Bij of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResBijPf.lean#L138-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResBijPf.lean#L138-L154

import Definitions.hex_53.hex_44.Def_Development_EtaleCohomology_EtaleSheaves_HZeroPf
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_97.hex_f8.Def_Development_EtaleCohomology_EtaleSheaves_ResBijPf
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
open LateralTheory LateralTheory.E LateralTheory.E.ResBijPf
variable {q : ℕ} {i : ℤ}

theorem LateralTheory.E.ResBijPf.ResBij_of (hT : TwSec) : LateralTheory.E.HZeroPf.ResBij := by sorry
