-- Prove2me | Theorems.hex_9c.hex_33.Thm_GlobalTheory_ChainPts_SysB_TanDual_eval_bijective
-- name    : GlobalTheory.ChainPts.SysB.TanDual.eval_bijective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T00:52:15.395881+00:00
-- url     : https://prove2.me/theorems/9c334554-5d01-5b82-aeb4-bcfc1f71e2b6
-- title:
--   Tan Dual: eval bijective
-- statement:
--   The Tan Dual construction uses the eval bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDualBasis.lean#L22-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDualBasis.lean#L22-L61

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_c9.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSectionsFormFrame
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoToBidualOfLocalFrames
import Definitions.hex_48.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsTanBasisOfUniqueCombination
import Definitions.hex_57.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualBasis
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField TopologicalSpace MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.LieMet GlobalTheory.LocM GlobalTheory.LocM.TanPair
open GlobalTheory.Twist (resM resM_self)
open ReciprocityTheory.ChartRestriction.G.Pdiv (specO ptMap LieG dualScale)
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.TanDual

theorem GlobalTheory.ChainPts.SysB.TanDual.eval_bijective {R : Type} [CommRing R] (G : Over (Sp R)) [GrpObj G] [QuasiSeparated G.hom] [Smooth G.hom] {r : ℕ}
    (b : Module.Basis (Fin r) R (Pdiv.omega G)) : Function.Bijective fun (v : LieG G) (m : Fin r) => (b m).1 v := by sorry
