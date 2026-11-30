-- Prove2me | Theorems.hex_cc.hex_40.Thm_LateralTheory_E_LeafConsPfA_HK_pull_mk
-- name    : LateralTheory.E.LeafConsPfA.HK_pull_mk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:49:29.296543+00:00
-- url     : https://prove2.me/theorems/cc407b4a-297c-5e46-a358-b3fe64c5e173
-- title:
--   Leaf Cons Pf A: HK pull mk
-- statement:
--   The Leaf Cons Pf A construction uses the HK pull mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafConsPfA.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafConsPfA.lean#L9-L10

import Definitions.hex_da.hex_ad.Def_Development_EtaleCohomology_EtaleSheaves_LeafRepCut
import Definitions.hex_62.hex_4a.Def_Development_EtaleCohomology_EtaleSheaves_LeafConsPfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafConsPfA
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut

theorem LateralTheory.E.LeafConsPfA.HK_pull_mk (R : Type) [CommRing R] {K L : Cx R} (f : K ⟶ L) (F : Shv R) (n : ℤ) (z : Cocycle L (res R F) n) :
    HK.pull R f F n (CohomologyClass.mk z) = CohomologyClass.mk (zcomp (Cocycle.ofHom f) z (zero_add n)) := by sorry
