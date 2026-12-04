-- Prove2me | Theorems.hex_9b.hex_91.Thm_GlobalTheory_SplitHecke_phi_actO
-- name    : GlobalTheory.SplitHecke.phi_actO
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:49:33.169892+00:00
-- url     : https://prove2.me/theorems/9b91a424-be2e-53b1-89b6-799b4862c5cb
-- title:
--   Split Hecke: phi act O
-- statement:
--   The Split Hecke construction uses the phi act O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardInversePrimeRepsIntegralRightMulHecke.lean#L296-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardInversePrimeRepsIntegralRightMulHecke.lean#L296-L303

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_ff.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardKerSubspacesAndHeckePolyOfConvolutionStatement
import Definitions.hex_ea.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotentStatement
import Definitions.hex_96.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCardStatement
import Definitions.hex_9e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitFrameSelfDualLatticeCompletionStatement
import Definitions.hex_f0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLatticeIffIntegralMatrixSplitChartStatement
import Definitions.hex_6d.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplitStatement
import Definitions.hex_c0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitSupportedUnitaryComponentStatement
import Definitions.hex_06.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeElementComponentMemStandardDoubleCosetStatement
import Definitions.hex_e4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankReductionRangeAddCorankStatement
import Definitions.hex_e1.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardCosetsEqSubspacesKernelResidueStatement
import Definitions.hex_44.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCardMatricesMulEqZeroStatement
import Definitions.hex_b1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardSubspacesKerTransposeEqCardRangeStatement
import Definitions.hex_ba.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardInversePrimeRepsIntegralRightMulHecke
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum Formalism.IndefR.Mult IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitHecke
open IsLocalRing GlobalTheory.SplitScalar GlobalTheory.AdelicLatMove
variable {D : D7} {e : AE D} {v : HeightOneSpectrum (𝓞 D.host.F)} {π : AE D →+* Fv D.host.F v}
variable {S T : HSp D}
variable {βS : GL (Fin S.rank) (Fv D.host.F v)} {βT : GL (Fin T.rank) (Fv D.host.F v)} {c : Fv D.host.F v}

theorem GlobalTheory.SplitHecke.phi_actO (g : GA D S) (h : GA D T) (u : WO S T) :
    phi π βS βT c (actO S T g⁻¹ h⁻¹ u) = ((rho T π βT h)⁻¹).1 * phi π βS βT c u * (rho S π βS g).1 := by sorry
