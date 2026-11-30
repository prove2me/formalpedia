-- Prove2me | Theorems.hex_a3.hex_a2.Thm_GlobalTheory_TupleNorm_exists_pow_twist_veryAmple
-- name    : GlobalTheory.TupleNorm.exists_pow_twist_veryAmple
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:11:18.075939+00:00
-- url     : https://prove2.me/theorems/a3a24b01-49f4-5010-baef-34a53a61770c
-- title:
--   Tuple Norm: exists pow twist very Ample
-- statement:
--   The Tuple Norm construction uses the exists pow twist very Ample property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/EssFiniteTypeOfFiniteDimensional.lean#L406-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/EssFiniteTypeOfFiniteDimensional.lean#L406-L410

import Mathlib
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_5a.hex_55.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_FlatImageOfOverFractionFieldOfValuationRing
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_b5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIntegralRatioRingIffMemAdjoin
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Definitions.hex_e2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EssFiniteTypeOfFiniteDimensional
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG valR lbPow LBIso IsProjOver isProper_str)
open ReciprocityTheory.ChartRestriction.G.Semi (LB)
open GlobalTheory.QCoh.Qcqs GlobalTheory.ProjSpace GlobalTheory.Points GlobalTheory.TupleCone GlobalTheory.TuplePoint
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.TupleNorm
variable {L : Type} [Field L]
variable (o : Type) [CommRing o] [Algebra o L] {r m : ℕ} (t : Fin (r + 1) → L) (ht : t ≠ 0)
variable [IsDedekindDomain o] [CharZero L] [Algebra.EssFiniteType o L]

theorem GlobalTheory.TupleNorm.exists_pow_twist_veryAmple : ∃ (e : ℕ) (_ : 0 < e) (M : ℕ) (φ : Nm o t ht ⟶ PSpace o M),
    IsClosedImmersion φ ∧ φ ≫ PSpace.str o M = str o t ht ∧
      LBIso (lbPow (twist o t ht) e) ((O1 o M).pull φ) := by sorry
