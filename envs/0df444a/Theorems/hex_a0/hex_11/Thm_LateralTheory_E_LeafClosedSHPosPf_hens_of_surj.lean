-- Prove2me | Theorems.hex_a0.hex_11.Thm_LateralTheory_E_LeafClosedSHPosPf_hens_of_surj
-- name    : LateralTheory.E.LeafClosedSHPosPf.hens_of_surj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:56:10.873714+00:00
-- url     : https://prove2.me/theorems/a01159ee-628a-50e8-84d1-fdef237257e3
-- title:
--   Leaf Closed SHPos Pf: hens of surj
-- statement:
--   The Leaf Closed SHPos Pf construction uses the hens of surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafClosedSHPosPf.lean#L8-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafClosedSHPosPf.lean#L8-L30

import Definitions.hex_29.hex_17.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanBPf
import Definitions.hex_d3.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LeafClosedSHPosPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial IsLocalRing GlobalTheory.EtC LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafClosedSHPosPf

theorem LateralTheory.E.LeafClosedSHPosPf.hens_of_surj {A B : Type} [CommRing A] [CommRing B] [HenselianLocalRing A] [Nontrivial B]
    (φ : A →+* B) (hφ : Function.Surjective φ) : HenselianLocalRing B := by sorry
