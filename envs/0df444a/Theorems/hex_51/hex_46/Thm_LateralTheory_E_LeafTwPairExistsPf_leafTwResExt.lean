-- Prove2me | Theorems.hex_51.hex_46.Thm_LateralTheory_E_LeafTwPairExistsPf_leafTwResExt
-- name    : LateralTheory.E.LeafTwPairExistsPf.leafTwResExt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:51:44.533732+00:00
-- url     : https://prove2.me/theorems/5146ba47-94a6-5ab6-a2ec-fc4703e282bc
-- title:
--   Leaf Tw Pair Exists Pf: leaf Tw Res Ext
-- statement:
--   The Leaf Tw Pair Exists Pf construction uses the leaf Tw Res Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwPairExistsPfExt.lean#L35-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwPairExistsPfExt.lean#L35-L55

import Definitions.hex_16.hex_c2.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairExistsPf
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Definitions.hex_15.hex_af.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairExistsPfExt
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
variable (q : ℕ) (k : ℤ)

theorem LateralTheory.E.LeafTwPairExistsPf.leafTwResExt : LeafTwResExt := by sorry
