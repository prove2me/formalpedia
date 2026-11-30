-- Prove2me | Theorems.hex_a7.hex_81.Thm_LateralTheory_E_LeafRootLocPf_kpair_surj
-- name    : LateralTheory.E.LeafRootLocPf.kpair_surj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:32:02.616746+00:00
-- url     : https://prove2.me/theorems/a781562a-13f3-5405-8579-2557a8e0dcd4
-- title:
--   Leaf Root Loc Pf: kpair surj
-- statement:
--   The Leaf Root Loc Pf construction uses the kpair surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRootLocPf.lean#L26-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRootLocPf.lean#L26-L46

import Definitions.hex_22.hex_88.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassRootLocalization
import Definitions.hex_43.hex_ee.Def_Development_EtaleCohomology_EtaleSheaves_LeafRootLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafRootLocPf

theorem LateralTheory.E.LeafRootLocPf.kpair_surj {A : Type} [CommRing A] (q : ℕ) [NeZero q] (c : A) (hc : c * q = 1) (u : Aˣ) :
    Function.Surjective (PrimeSpectrum.comap (algebraMap A (kpair q c hc (u : A)).Ring)) := by sorry
