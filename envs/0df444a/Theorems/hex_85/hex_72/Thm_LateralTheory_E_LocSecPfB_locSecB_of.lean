-- Prove2me | Theorems.hex_85.hex_72.Thm_LateralTheory_E_LocSecPfB_locSecB_of
-- name    : LateralTheory.E.LocSecPfB.locSecB_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:50:45.099144+00:00
-- url     : https://prove2.me/theorems/85720f23-a499-5e5b-8573-2687cb0b793c
-- title:
--   Loc Sec Pf B: loc Sec B of
-- statement:
--   The Loc Sec Pf B construction uses the loc Sec B of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocSecPfB.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocSecPfB.lean#L18-L21

import Definitions.hex_db.hex_a5.Def_Development_EtaleCohomology_EtaleSheaves_LocSecPfA
import Definitions.hex_85.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_LocSecPfB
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

theorem LateralTheory.E.LocSecPfB.locSecB_of (h1 : HomSec) (h2 : ClassSec) : LateralTheory.E.LocSecPf.LocSecB := by sorry
