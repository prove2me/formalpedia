-- Prove2me | Theorems.hex_49.hex_da.Thm_P2M_GlobalTheory_TwU_LawAll_linSub_C_mul__08ce65acdb0c
-- name    : P2M_GlobalTheory_TwU_LawAll_linSub_C_mul__08ce65acdb0c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:40:56.847654+00:00
-- url     : https://prove2.me/theorems/49dabdaf-0d1f-56d3-b1aa-a05e8e9b0165
-- title:
--   P2 M Global Theory Tw U Law All lin Sub C mul  08ce65acdb0c: P2 M Global Theory Tw U Law All lin Sub C mul  08ce65acdb0c
-- statement:
--   The P2 M Global Theory Tw U Law All lin Sub C mul  08ce65acdb0c construction uses the P2 M Global Theory Tw U Law All lin Sub C mul  08ce65acdb0c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IteratedFDerivConstSmulOfNe.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IteratedFDerivConstSmulOfNe.lean#L35-L38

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

theorem P2M_GlobalTheory_TwU_LawAll_linSub_C_mul__08ce65acdb0c (B : σ → σ → R) (a : R) (f : MvPowerSeries σ R) :
    linSub B (MvPowerSeries.C a * f) = MvPowerSeries.C a * linSub B f := by sorry

alias «GlobalTheory».«TwU».«LawAll».«linSub_C_mul'» := P2M_GlobalTheory_TwU_LawAll_linSub_C_mul__08ce65acdb0c
