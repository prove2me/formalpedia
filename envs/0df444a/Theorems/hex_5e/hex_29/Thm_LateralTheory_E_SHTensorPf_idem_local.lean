-- Prove2me | Theorems.hex_5e.hex_29.Thm_LateralTheory_E_SHTensorPf_idem_local
-- name    : LateralTheory.E.SHTensorPf.idem_local
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:39:42.506661+00:00
-- url     : https://prove2.me/theorems/5e291506-7f34-5cee-8dab-ba91b306965a
-- title:
--   SHTensor Pf: idem local
-- statement:
--   The SHTensor Pf construction uses the idem local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SHTensorPf.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SHTensorPf.lean#L21-L25

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_a0.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_SHTensorPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.SHTensorPf

theorem LateralTheory.E.SHTensorPf.idem_local (R : Type) [CommRing R] [IsLocalRing R] (e : R) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by sorry
