-- Prove2me | Theorems.hex_6d.hex_83.Thm_GlobalTheory_ProjCone_exists_evalAway
-- name    : GlobalTheory.ProjCone.exists_evalAway
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T07:55:48.456011+00:00
-- url     : https://prove2.me/theorems/6d8368b1-0071-5202-ac2a-3c54b782c0fa
-- title:
--   Proj Cone: exists eval Away
-- statement:
--   The Proj Cone construction uses the exists eval Away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ToricGeometry/AlgebraMapZeroSurjective.lean#L122-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ToricGeometry/AlgebraMapZeroSurjective.lean#L122-L148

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

theorem GlobalTheory.ProjCone.exists_evalAway (c : σ) (p : σ → ℂ) (hp : ∀ F ∈ I, eval p F = 0) (hc : p c ≠ 0) :
    ∃ e : HomogeneousLocalization.Away (quotGrading I) (coord I c) →+* ℂ,
      ∀ F, e (dehom I c F) = eval (fun c' => p c' / p c) F := by sorry
