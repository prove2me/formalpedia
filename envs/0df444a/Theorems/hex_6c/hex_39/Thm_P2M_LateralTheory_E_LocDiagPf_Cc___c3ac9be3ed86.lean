-- Prove2me | Theorems.hex_6c.hex_39.Thm_P2M_LateralTheory_E_LocDiagPf_Cc___c3ac9be3ed86
-- name    : P2M_LateralTheory_E_LocDiagPf_Cc___c3ac9be3ed86
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:58:58.247273+00:00
-- url     : https://prove2.me/theorems/6c39f925-ee0e-406b-8057-11cc652d46ac
-- title:
--   P2 M Lateral Theory E Loc Diag Pf Cc   c3ac9be3ed86: P2 M Lateral Theory E Loc Diag Pf Cc   c3ac9be3ed86
-- statement:
--   The P2 M Lateral Theory E Loc Diag Pf Cc   c3ac9be3ed86 construction uses the P2 M Lateral Theory E Loc Diag Pf Cc   c3ac9be3ed86 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocDiagPf.lean#L92-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocDiagPf.lean#L92-L92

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

theorem P2M_LateralTheory_E_LocDiagPf_Cc___c3ac9be3ed86 (s : Finset p.asIdeal.primeCompl) : ((Cc p).ι.app s).hom = toLoc p s := by sorry

alias «LateralTheory».«E».«LocDiagPf».«Cc_ι» := P2M_LateralTheory_E_LocDiagPf_Cc___c3ac9be3ed86
