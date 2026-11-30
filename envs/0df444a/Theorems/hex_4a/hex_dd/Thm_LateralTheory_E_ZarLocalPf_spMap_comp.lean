-- Prove2me | Theorems.hex_4a.hex_dd.Thm_LateralTheory_E_ZarLocalPf_spMap_comp
-- name    : LateralTheory.E.ZarLocalPf.spMap_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:53:29.535835+00:00
-- url     : https://prove2.me/theorems/4add8556-d59b-5571-9daf-d7dfbf1b39d5
-- title:
--   Zar Local Pf: sp Map comp
-- statement:
--   The Zar Local Pf construction uses the sp Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZarLocalPf.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZarLocalPf.lean#L16-L18

import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
import Definitions.hex_9e.hex_60.Def_Development_EtaleCohomology_EtaleSheaves_ZarLocalPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ZarLocalPf

theorem LateralTheory.E.ZarLocalPf.spMap_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    spMap (g.comp f) = spMap g ≫ spMap f := by sorry
