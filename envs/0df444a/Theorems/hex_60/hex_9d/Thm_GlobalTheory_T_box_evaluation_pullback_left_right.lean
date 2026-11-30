-- Prove2me | Theorems.hex_60.hex_9d.Thm_GlobalTheory_T_box_evaluation_pullback_left_right
-- name    : GlobalTheory.T.box_evaluation_pullback_left_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:18:32.702736+00:00
-- url     : https://prove2.me/theorems/609d123a-cb75-51e8-ac1e-683ea1ffa989
-- title:
--   T: box evaluation pullback left right
-- statement:
--   The T construction uses the box evaluation pullback left right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoxEvaluationPullbackLeftRightStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoxEvaluationPullbackLeftRightStatement.lean#L6-L7

import Mathlib
import Definitions.hex_70.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoxEvaluationPullbackLeftRight
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_2e.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoxEvaluationPullbackLeftRightStatement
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

theorem GlobalTheory.T.box_evaluation_pullback_left_right : ∀ {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R) (T₀ : C) (ε : F.obj T₀ →ₐ[R] R) (x : Cn F 1) (_ : dn F 1 x = 0), pulln (boxE F T₀ ε) 1 (pulln (boxL F) 1 x) = 0 ∧ pulln (boxE F T₀ ε) 1 (pulln (boxR F) 1 x) = x := by sorry
