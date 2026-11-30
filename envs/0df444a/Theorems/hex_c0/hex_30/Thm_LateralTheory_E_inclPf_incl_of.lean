-- Prove2me | Theorems.hex_c0.hex_30.Thm_LateralTheory_E_inclPf_incl_of
-- name    : LateralTheory.E.inclPf.incl_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:31:57.974297+00:00
-- url     : https://prove2.me/theorems/c0303e34-6f82-5703-9bea-dd887695b96c
-- title:
--   incl Pf: incl of
-- statement:
--   The incl Pf construction uses the incl of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/inclPf.lean#L136-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/inclPf.lean#L136-L140

import Definitions.hex_a5.hex_43.Def_Development_EtaleCohomology_EtaleSheaves_stupidPf
import Definitions.hex_44.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_inclPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC CochainComplex.HomComplex LateralTheory.E.CxDescPf
open LateralTheory LateralTheory.E LateralTheory.E.inclPf
universe v u

theorem LateralTheory.E.inclPf.incl_of : LateralTheory.E.stupidPf.incl := by sorry
