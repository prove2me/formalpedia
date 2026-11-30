-- Prove2me | Theorems.hex_aa.hex_99.Thm_LateralTheory_E_LeafTwPairExistsPf_ext_homotopy
-- name    : LateralTheory.E.LeafTwPairExistsPf.ext_homotopy
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:51:41.297964+00:00
-- url     : https://prove2.me/theorems/aa99d391-1115-5cfe-aaec-01603d252d52
-- title:
--   Leaf Tw Pair Exists Pf: ext homotopy
-- statement:
--   The Leaf Tw Pair Exists Pf construction uses the ext homotopy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwPairExistsPfExt.lean#L15-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwPairExistsPfExt.lean#L15-L33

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

theorem LateralTheory.E.LeafTwPairExistsPf.ext_homotopy {S T L : Cx (ZMod q)} (ε : S ⟶ T) [QuasiIso ε] (a : S ⟶ L) [L.IsKInjective] :
    ∃ u : T ⟶ L, Nonempty (Homotopy (ε ≫ u) a) := by sorry
