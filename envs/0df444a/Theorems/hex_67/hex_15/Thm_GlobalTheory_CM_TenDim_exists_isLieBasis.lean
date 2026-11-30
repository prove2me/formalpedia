-- Prove2me | Theorems.hex_67.hex_15.Thm_GlobalTheory_CM_TenDim_exists_isLieBasis
-- name    : GlobalTheory.CM.TenDim.exists_isLieBasis
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:45:50.730369+00:00
-- url     : https://prove2.me/theorems/671559aa-82a5-5a7d-ac6f-7daea5e28a13
-- title:
--   Ten Dim: exists is Lie Basis
-- statement:
--   The Ten Dim construction uses the exists is Lie Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/CmTensorSmoothOfRelativeDimension.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/CmTensorSmoothOfRelativeDimension.lean#L28-L31

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_9a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegersOfCmFieldConjStructure
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_6c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmTensorSmoothOfRelativeDimension
import Theorems.hex_b8.hex_0c.Thm_GlobalTheory_KeyPow_exists_isLieBasis
import Theorems.hex_da.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_isLieBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.TenDim

theorem GlobalTheory.CM.TenDim.exists_isLieBasis {k : Type} [Field k] (G : Over (Sp k)) [GrpObj G] [IsCommMonObj G] {n : ℕ}
    (h : SmoothOfRelativeDimension n G.hom) : ∃ v : Fin n → (epsR k ⟶ G), IsLieBasis v := by sorry
