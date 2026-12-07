-- Prove2me | Theorems.hex_6f.hex_0f.Thm_GlobalTheory_OrthW_inner_eq_zero_of_eig
-- name    : GlobalTheory.OrthW.inner_eq_zero_of_eig
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:52:50.107609+00:00
-- url     : https://prove2.me/theorems/6f0f1ef7-a976-5321-a6fa-d7afdd150ded
-- title:
--   Orth W: inner eq zero of eig
-- statement:
--   The Orth W construction uses the inner eq zero of eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WFormsPartsOfDistinctTypesOrthogonal.lean#L31-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WFormsPartsOfDistinctTypesOrthogonal.lean#L31-L47

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_58.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSphericalOperatorsRowsNormalEigenspacesStatement
import Definitions.hex_55.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalOperatorsFormsOnRankSpaceNormalStatement
import Definitions.hex_8c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreClausesOfWeakCharacterisation
import Definitions.hex_15.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLabelThetaLiftSpaceIffDualStatement
import Definitions.hex_de.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalRowPartsOfDistinctTypesStatement
import Definitions.hex_73.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WFormsPartsOfDistinctTypesOrthogonal
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram evC dualC)
open GlobalTheory GlobalTheory.OrthW

theorem GlobalTheory.OrthW.inner_eq_zero_of_eig {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (T S : H →ₗ[ℂ] H) (hadj : LinearMap.adjoint T = S) {a b b' : ℂ} {x y : H} (hx : T x = a • x) (hy : T y = b • y)
    (hy' : S y = b' • y) (hne : a ≠ b) : ⟪x, y⟫_ℂ = 0 := by sorry
