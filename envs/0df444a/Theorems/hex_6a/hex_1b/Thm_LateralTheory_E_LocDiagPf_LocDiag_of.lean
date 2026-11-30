-- Prove2me | Theorems.hex_6a.hex_1b.Thm_LateralTheory_E_LocDiagPf_LocDiag_of
-- name    : LateralTheory.E.LocDiagPf.LocDiag_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:58:02.536979+00:00
-- url     : https://prove2.me/theorems/6a1be785-efeb-5e1c-b62f-a14b0dabed21
-- title:
--   Loc Diag Pf: Loc Diag of
-- statement:
--   The Loc Diag Pf construction uses the Loc Diag of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocDiagPf.lean#L138-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocDiagPf.lean#L138-L145

import Definitions.hex_9e.hex_60.Def_Development_EtaleCohomology_EtaleSheaves_ZarLocalPf
import Definitions.hex_a7.hex_68.Def_Development_EtaleCohomology_EtaleSheaves_LocDiagPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LocDiagPf
variable {S : Type} [CommRing S] (p : PrimeSpectrum S)

theorem LateralTheory.E.LocDiagPf.LocDiag_of : LateralTheory.E.ZarLocalPf.LocDiag := by sorry
