-- Prove2me | Theorems.hex_58.hex_a2.Thm_LateralTheory_E_IdemCoverPf_coord_alg
-- name    : LateralTheory.E.IdemCoverPf.coord_alg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:42:14.891145+00:00
-- url     : https://prove2.me/theorems/58a245bf-24fb-5cb8-b767-eeb597155dc4
-- title:
--   Idem Cover Pf: coord alg
-- statement:
--   The Idem Cover Pf construction uses the coord alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemCoverPf.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemCoverPf.lean#L22-L23

import Definitions.hex_50.hex_0c.Def_Development_EtaleCohomology_EtaleSheaves_DomCoverPf
import Definitions.hex_84.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_IdemCoverPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory
open LateralTheory LateralTheory.E LateralTheory.E.IdemCoverPf
variable (C : Type) [CommRing C]
variable {C}

theorem LateralTheory.E.IdemCoverPf.coord_alg (c : C) (p : PrimeSpectrum C) :
    ((algebraMap C (D C) c : D C) : P C) p = Ideal.Quotient.mk p.asIdeal c := by sorry
