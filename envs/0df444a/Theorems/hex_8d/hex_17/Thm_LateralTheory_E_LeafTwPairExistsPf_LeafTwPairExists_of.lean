-- Prove2me | Theorems.hex_8d.hex_17.Thm_LateralTheory_E_LeafTwPairExistsPf_LeafTwPairExists_of
-- name    : LateralTheory.E.LeafTwPairExistsPf.LeafTwPairExists_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:32:12.088131+00:00
-- url     : https://prove2.me/theorems/8d17fee1-ce71-5974-a674-554d32d3de9a
-- title:
--   Leaf Tw Pair Exists Pf: Leaf Tw Pair Exists of
-- statement:
--   The Leaf Tw Pair Exists Pf construction uses the Leaf Tw Pair Exists of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwPairExistsPf.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwPairExistsPf.lean#L44-L49

import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_16.hex_c2.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairExistsPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwPairExistsPf
variable {R : Type} [CommRing R]

theorem LateralTheory.E.LeafTwPairExistsPf.LeafTwPairExists_of (h1 : LeafTwTensEx) (h2 : LeafTwTensRes) (h3 : LeafTwResExt) :
    LateralTheory.E.CupProductRingLaws.LeafTwPairExists := by sorry
