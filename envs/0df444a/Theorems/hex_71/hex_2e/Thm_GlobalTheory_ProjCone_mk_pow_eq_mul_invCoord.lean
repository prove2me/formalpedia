-- Prove2me | Theorems.hex_71.hex_2e.Thm_GlobalTheory_ProjCone_mk_pow_eq_mul_invCoord
-- name    : GlobalTheory.ProjCone.mk_pow_eq_mul_invCoord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T07:40:17.623449+00:00
-- url     : https://prove2.me/theorems/712ebb82-de2f-5c00-905e-918061976cf5
-- title:
--   Proj Cone: mk pow eq mul inv Coord
-- statement:
--   The Proj Cone construction uses the mk pow eq mul inv Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ToricGeometry/AlgebraMapZeroSurjective.lean#L60-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ToricGeometry/AlgebraMapZeroSurjective.lean#L60-L67

import Mathlib
import Definitions.hex_a2.hex_b7.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypA
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_a8.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_AlgebraMapZeroSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.ProjCone
variable {σ : Type} (I : Ideal (MvPolynomial σ ℂ)) [GradedAlgebra (quotGrading I)]
omit [GradedAlgebra (quotGrading I)]

theorem GlobalTheory.ProjCone.mk_pow_eq_mul_invCoord (c : σ) (a : MvPolynomial σ ℂ ⧸ I) (n : ℕ)
    (h : coord I c ^ n ∈ Submonoid.powers (coord I c)) :
    (Localization.mk a ⟨coord I c ^ n, h⟩ : Localization.Away (coord I c)) =
      Localization.mk a 1 * invCoord I c ^ n := by sorry
