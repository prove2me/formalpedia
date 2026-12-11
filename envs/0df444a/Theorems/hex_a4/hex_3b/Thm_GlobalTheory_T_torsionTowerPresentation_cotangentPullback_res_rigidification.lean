-- Prove2me | Theorems.hex_a4.hex_3b.Thm_GlobalTheory_T_torsionTowerPresentation_cotangentPullback_res_rigidification
-- name    : GlobalTheory.T.torsionTowerPresentation_cotangentPullback_res_rigidification
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T11:39:23.428174+00:00
-- url     : https://prove2.me/theorems/a43b080c-905a-5dc5-97e5-07dea06aa7ff
-- title:
--   T: torsion Tower Presentation cotangent Pullback res rigidification
-- statement:
--   The T construction uses the torsion Tower Presentation cotangent Pullback res rigidification property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionTowerPresentationCotangentPullbackResRigiStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionTowerPresentationCotangentPullbackResRigiStatement.lean#L10-L11

import Mathlib
import Definitions.hex_65.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionTowerPresentationCotangentPullbackResRigi
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_c6.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionTowerPresentationCotangentPullbackResRigiStatement
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.torsionTowerPresentation_cotangentPullback_res_rigidification : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (p : ℕ) (G : PDivGroup p R) (t : G.TorsionTower A) (c : primDR A) (d : Dat t c) (n : ℕ), cotMap (G.res n) (d.om (n + 1)) = d.om n := by sorry
