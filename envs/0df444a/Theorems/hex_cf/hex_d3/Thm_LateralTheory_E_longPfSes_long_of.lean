-- Prove2me | Theorems.hex_cf.hex_d3.Thm_LateralTheory_E_longPfSes_long_of
-- name    : LateralTheory.E.longPfSes.long_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:09:09.972223+00:00
-- url     : https://prove2.me/theorems/cfd31b60-5457-5c28-bc86-e36a393ece7c
-- title:
--   long Pf Ses: long of
-- statement:
--   The long Pf Ses construction uses the long of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/longPfSes.lean#L123-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/longPfSes.lean#L123-L123

import Definitions.hex_f3.hex_30.Def_Development_EtaleCohomology_EtaleSheaves_longPf
import Definitions.hex_3b.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_longPfSes
import Theorems.hex_ae.hex_13.Thm_LateralTheory_E_longPf_long_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.longPfSes
open LateralTheory.E.CxDescPf
variable {R : Type} [CommRing R]

theorem LateralTheory.E.longPfSes.long_of (hLES : LateralTheory.E.longPf.LES) : LateralTheory.E.CxDescPf.long := by sorry
