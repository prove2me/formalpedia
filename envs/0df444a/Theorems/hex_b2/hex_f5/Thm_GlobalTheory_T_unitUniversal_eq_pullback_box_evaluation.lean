-- Prove2me | Theorems.hex_b2.hex_f5.Thm_GlobalTheory_T_unitUniversal_eq_pullback_box_evaluation
-- name    : GlobalTheory.T.unitUniversal_eq_pullback_box_evaluation
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:52:45.182025+00:00
-- url     : https://prove2.me/theorems/b2f59c73-f0aa-55e1-bb16-49fb3d1919c2
-- title:
--   T: unit Universal eq pullback box evaluation
-- statement:
--   The T construction uses the unit Universal eq pullback box evaluation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitUniversalEqPullbackBoxEvaluationStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitUniversalEqPullbackBoxEvaluationStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ae.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitUniversalEqPullbackBoxEvaluation
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_63.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitUniversalEqPullbackBoxEvaluationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitUniversal_eq_pullback_box_evaluation : ∀ {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R) [Finite (Fin (0 + 1) ⥤ C)] (T₀ : C) (ε : F.obj T₀ →ₐ[R] R) (n : ℕ) (w : Cn (box F) n), UU F (evF F T₀ ε) n w = pulln (boxE F T₀ ε) n w := by sorry
