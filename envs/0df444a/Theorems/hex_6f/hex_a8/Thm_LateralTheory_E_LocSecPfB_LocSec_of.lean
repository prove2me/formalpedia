-- Prove2me | Theorems.hex_6f.hex_a8.Thm_LateralTheory_E_LocSecPfB_LocSec_of
-- name    : LateralTheory.E.LocSecPfB.LocSec_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:52:28.916723+00:00
-- url     : https://prove2.me/theorems/6fa8deba-b7b4-5366-8664-a2b2f8121c94
-- title:
--   Loc Sec Pf B: Loc Sec of
-- statement:
--   The Loc Sec Pf B construction uses the Loc Sec of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocSecPfB.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocSecPfB.lean#L23-L24

import Definitions.hex_db.hex_a5.Def_Development_EtaleCohomology_EtaleSheaves_LocSecPfA
import Definitions.hex_85.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_LocSecPfB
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LocSecPfB

theorem LateralTheory.E.LocSecPfB.LocSec_of (h1 : HomSec) (h2 : ClassSec) : LateralTheory.E.LeafLocPf.LocSec := by sorry
