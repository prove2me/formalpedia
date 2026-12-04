-- Prove2me | Theorems.hex_7e.hex_34.Thm_GlobalTheory_T_rationalUnitaryLagrangianAction_eq_of_mem_frameUnipotent
-- name    : GlobalTheory.T.rationalUnitaryLagrangianAction_eq_of_mem_frameUnipotent
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:08:51.547277+00:00
-- url     : https://prove2.me/theorems/7e349e1d-2bda-5721-a58d-33c96e499643
-- title:
--   T: rational Unitary Lagrangian Action eq of mem frame Unipotent
-- statement:
--   The T construction uses the rational Unitary Lagrangian Action eq of mem frame Unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RationalUnitaryLagrangianActionEqOfMemFrameUnipoStatement.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RationalUnitaryLagrangianActionEqOfMemFrameUnipoStatement.lean#L16-L17

import Mathlib
import Definitions.hex_0d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalUnitaryLagrangianActionEqOfMemFrameUnipo
import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_22.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWeilDatumOOneOfRankZero
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_99.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActEquivSymmApply
import Definitions.hex_0d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalUnitaryLagrangianActionEqOfMemFrameUnipoStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rationalUnitaryLagrangianAction_eq_of_mem_frameUnipotent : ∀ (D : D7) (W : HSp D) (Y : Lag W) (s : ℕ) (I : Matrix (Fin W.rank) (Fin s) D.host.E), IsIsoFrame W I → Submodule.span D.host.E (Set.range I.transpose) = Y.1.comap (LinearMap.inl D.host.E _ _) → ∀ n : GQ W, (n : GA D W) ∈ NI W I → GlobalTheory.RallisCusp.lagAct W n Y = Y := by sorry
