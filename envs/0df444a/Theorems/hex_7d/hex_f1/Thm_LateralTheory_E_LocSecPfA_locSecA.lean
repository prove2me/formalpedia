-- Prove2me | Theorems.hex_7d.hex_f1.Thm_LateralTheory_E_LocSecPfA_locSecA
-- name    : LateralTheory.E.LocSecPfA.locSecA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:46:07.20437+00:00
-- url     : https://prove2.me/theorems/7df1f9a7-0e52-5b95-9617-7562d315d48f
-- title:
--   Loc Sec Pf A: loc Sec A
-- statement:
--   The Loc Sec Pf A construction uses the loc Sec A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocSecPfA.lean#L30-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocSecPfA.lean#L30-L30

import Definitions.hex_20.hex_46.Def_Development_EtaleCohomology_EtaleSheaves_LocSecPf
import Definitions.hex_db.hex_a5.Def_Development_EtaleCohomology_EtaleSheaves_LocSecPfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LocSecPfA
variable (R : Type) [CommRing R]

theorem LateralTheory.E.LocSecPfA.locSecA : LateralTheory.E.LocSecPf.LocSecA := by sorry
