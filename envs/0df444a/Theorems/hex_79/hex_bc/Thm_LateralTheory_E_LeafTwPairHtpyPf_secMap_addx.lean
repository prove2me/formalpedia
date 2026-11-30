-- Prove2me | Theorems.hex_79.hex_bc.Thm_LateralTheory_E_LeafTwPairHtpyPf_secMap_addx
-- name    : LateralTheory.E.LeafTwPairHtpyPf.secMap_addx
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:38:41.474126+00:00
-- url     : https://prove2.me/theorems/79bc87c0-c0e2-501a-b25e-158b248ac5e0
-- title:
--   Leaf Tw Pair Htpy Pf: sec Map addx
-- statement:
--   The Leaf Tw Pair Htpy Pf construction uses the sec Map addx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwPairHtpyPf.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwPairHtpyPf.lean#L31-L32

import Definitions.hex_92.hex_f2.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairUniquePf
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_61.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairHtpyPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwPairHtpyPf

theorem LateralTheory.E.LeafTwPairHtpyPf.secMap_addx {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} (x y : Sec F U) :
    Sec.map φ (x + y) = Sec.map φ x + Sec.map φ y := by sorry
