-- Prove2me | Theorems.hex_9e.hex_25.Thm_GlobalTheory_Spread_exists_fg_comp_eq_comp
-- name    : GlobalTheory.Spread.exists_fg_comp_eq_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T14:37:41.509334+00:00
-- url     : https://prove2.me/theorems/9e25c933-aefd-4ba4-a758-7fa2f6a7aabe
-- title:
--   Spread: exists fg comp eq comp
-- statement:
--   The Spread construction uses the exists fg comp eq comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/MorphismsSpreadOutToFgSubalgebra.lean#L198-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/MorphismsSpreadOutToFgSubalgebra.lean#L198-L209

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Spread
variable {k : Type} [CommRing k] {B Z : Scheme.{0}} (pB : B ⟶ Sp k)
variable (A : Type) [CommRing A] [Algebra k A]
variable {A} (pZ : Z ⟶ Sp k)

theorem GlobalTheory.Spread.exists_fg_comp_eq_comp [QuasiCompact pB] [LocallyOfFiniteType pZ]
    (R : Subalgebra k A) (hR : R.FG) (a b : pullback pB (spMap (algebraMap k R)) ⟶ Z)
    (ha : a ≫ pZ = pullback.fst _ _ ≫ pB) (hb : b ≫ pZ = pullback.fst _ _ ≫ pB)
    (hab : bcMap pB R.val ≫ a = bcMap pB R.val ≫ b) :
    ∃ (R' : Subalgebra k A) (h : R ≤ R'), R'.FG ∧
      bcMap pB (Subalgebra.inclusion h) ≫ a = bcMap pB (Subalgebra.inclusion h) ≫ b := by sorry
