-- Prove2me | Theorems.hex_ae.hex_13.Thm_LateralTheory_E_longPf_long_of
-- name    : LateralTheory.E.longPf.long_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:31:36.643545+00:00
-- url     : https://prove2.me/theorems/ae1304e9-b6ee-52f6-93a5-8f954950d42a
-- title:
--   long Pf: long of
-- statement:
--   The long Pf construction uses the long of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/longPf.lean#L63-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/longPf.lean#L63-L104

import Definitions.hex_87.hex_f7.Def_Development_EtaleCohomology_EtaleSheaves_CxDescPf
import Definitions.hex_f3.hex_30.Def_Development_EtaleCohomology_EtaleSheaves_longPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.longPf
open LateralTheory.E.CxDescPf

theorem LateralTheory.E.longPf.long_of (hLES : LES) (hSes : Ses) : LateralTheory.E.CxDescPf.long := by sorry
