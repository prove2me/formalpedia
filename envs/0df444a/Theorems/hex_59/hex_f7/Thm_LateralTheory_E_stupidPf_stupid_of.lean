-- Prove2me | Theorems.hex_59.hex_f7.Thm_LateralTheory_E_stupidPf_stupid_of
-- name    : LateralTheory.E.stupidPf.stupid_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:32:42.918925+00:00
-- url     : https://prove2.me/theorems/59f7fcfb-e925-4adf-91d7-d9745b9b211b
-- title:
--   stupid Pf: stupid of
-- statement:
--   The stupid Pf construction uses the stupid of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/stupidPf.lean#L41-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/stupidPf.lean#L41-L60

import Definitions.hex_87.hex_f7.Def_Development_EtaleCohomology_EtaleSheaves_CxDescPf
import Definitions.hex_a5.hex_43.Def_Development_EtaleCohomology_EtaleSheaves_stupidPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex LateralTheory.E.CxDescPf
open LateralTheory LateralTheory.E LateralTheory.E.stupidPf

theorem LateralTheory.E.stupidPf.stupid_of (h0 : trunc0) (hI : incl) : LateralTheory.E.CxDescPf.stupid := by sorry
