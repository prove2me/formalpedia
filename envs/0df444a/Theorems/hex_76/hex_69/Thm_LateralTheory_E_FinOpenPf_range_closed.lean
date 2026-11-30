-- Prove2me | Theorems.hex_76.hex_69.Thm_LateralTheory_E_FinOpenPf_range_closed
-- name    : LateralTheory.E.FinOpenPf.range_closed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:57:20.858115+00:00
-- url     : https://prove2.me/theorems/766984f4-3796-5937-9503-f24fbdca492d
-- title:
--   Fin Open Pf: range closed
-- statement:
--   The Fin Open Pf construction uses the range closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FinOpenPf.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FinOpenPf.lean#L8-L15

import Definitions.hex_5f.hex_b0.Def_Development_EtaleCohomology_EtaleSheaves_FinEtSectionPf
import Definitions.hex_61.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_FinOpenPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.FinOpenPf

theorem LateralTheory.E.FinOpenPf.range_closed (S C : Type) [CommRing S] [CommRing C] [Algebra S C] [Module.Finite S C] (e : C)
    (he : IsIdempotentElem e) :
    IsClosed (Set.range (PrimeSpectrum.comap ((algebraMap C (Localization.Away e)).comp (algebraMap S C)))) := by sorry
