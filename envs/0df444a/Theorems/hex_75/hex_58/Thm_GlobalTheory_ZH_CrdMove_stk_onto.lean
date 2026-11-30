-- Prove2me | Theorems.hex_75.hex_58.Thm_GlobalTheory_ZH_CrdMove_stk_onto
-- name    : GlobalTheory.ZH.CrdMove.stk_onto
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:25:18.990463+00:00
-- url     : https://prove2.me/theorems/7558cd0d-baaa-5d4c-8b93-61d297932011
-- title:
--   Crd Move: stk onto
-- statement:
--   The Crd Move construction uses the stk onto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/HomogeneousCoordinatesOfGeometricFibre.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/HomogeneousCoordinatesOfGeometricFibre.lean#L14-L18

import Mathlib
import Definitions.hex_8d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KfBijective
import Definitions.hex_8b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomogeneousCoordinatesOfGeometricFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory.UT GlobalTheory.ZH.ClassWeight
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.CrdMove

theorem GlobalTheory.ZH.CrdMove.stk_onto {F : Type} [Field F] (z : Sp F) : Function.Surjective (toStk z) := by sorry
