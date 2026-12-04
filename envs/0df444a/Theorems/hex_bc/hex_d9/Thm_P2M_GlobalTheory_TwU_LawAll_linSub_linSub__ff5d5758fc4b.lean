-- Prove2me | Theorems.hex_bc.hex_d9.Thm_P2M_GlobalTheory_TwU_LawAll_linSub_linSub__ff5d5758fc4b
-- name    : P2M_GlobalTheory_TwU_LawAll_linSub_linSub__ff5d5758fc4b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:41:06.625967+00:00
-- url     : https://prove2.me/theorems/bcd99f53-7aba-54f2-9a9c-b2cc81488c07
-- title:
--   P2 M Global Theory Tw U Law All lin Sub lin Sub  ff5d5758fc4b: P2 M Global Theory Tw U Law All lin Sub lin Sub  ff5d5758fc4b
-- statement:
--   The P2 M Global Theory Tw U Law All lin Sub lin Sub  ff5d5758fc4b construction uses the P2 M Global Theory Tw U Law All lin Sub lin Sub  ff5d5758fc4b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IteratedFDerivConstSmulOfNe.lean#L40-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IteratedFDerivConstSmulOfNe.lean#L40-L50

import Mathlib
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_2b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLatticesStatement
import Definitions.hex_48.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IteratedFDerivConstSmulOfNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.LawAll
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {σ R : Type} [Fintype σ] [CommRing R]

theorem P2M_GlobalTheory_TwU_LawAll_linSub_linSub__ff5d5758fc4b (U V : σ → σ → R) (f : MvPowerSeries σ R) :
    linSub U (linSub V f) = linSub (fun x y => ∑ z, V x z * U z y) f := by sorry

alias «GlobalTheory».«TwU».«LawAll».«linSub_linSub'» := P2M_GlobalTheory_TwU_LawAll_linSub_linSub__ff5d5758fc4b
