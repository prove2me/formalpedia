-- Prove2me | Theorems.hex_8b.hex_18.Thm_LateralTheory_E_LocSecPfC_LocSec_of
-- name    : LateralTheory.E.LocSecPfC.LocSec_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:05:12.103444+00:00
-- url     : https://prove2.me/theorems/8b18a52a-1061-530f-b4c1-9edf05576cca
-- title:
--   Loc Sec Pf C: Loc Sec of
-- statement:
--   The Loc Sec Pf C construction uses the Loc Sec of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocSecPfC.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocSecPfC.lean#L33-L34

import Definitions.hex_85.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_LocSecPfB
import Definitions.hex_09.hex_51.Def_Development_EtaleCohomology_EtaleSheaves_LocSecPfC
import Theorems.hex_6f.hex_a8.Thm_LateralTheory_E_LocSecPfB_LocSec_of
import Theorems.hex_45.hex_90.Thm_LateralTheory_E_LocSecPf_LocSec_of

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
open LateralTheory LateralTheory.E LateralTheory.E.LocSecPfC
variable (R : Type) [CommRing R] (X : Scheme.{0})

theorem LateralTheory.E.LocSecPfC.LocSec_of (h2 : LateralTheory.E.LocSecPfB.ClassSec) : LateralTheory.E.LeafLocPf.LocSec := by sorry
