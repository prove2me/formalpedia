-- Prove2me | Theorems.hex_c9.hex_6a.Thm_P2M_GlobalTheory_TwV_AdInt_norm_le_one_of_isIntegral__2abcaf27948f
-- name    : P2M_GlobalTheory_TwV_AdInt_norm_le_one_of_isIntegral__2abcaf27948f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T17:16:24.973489+00:00
-- url     : https://prove2.me/theorems/c96aa21e-7849-5e24-81c2-02a11bd68b4d
-- title:
--   P2 M Global Theory Tw V Ad Int norm le one of is Integral  2abcaf27948f: P2 M Global Theory Tw V Ad Int norm le one of is Integral  2abcaf27948f
-- statement:
--   The P2 M Global Theory Tw V Ad Int norm le one of is Integral  2abcaf27948f construction uses the P2 M Global Theory Tw V Ad Int norm le one of is Integral  2abcaf27948f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicFiniteDatumIntegralOffBadPrimes.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicFiniteDatumIntegralOffBadPrimes.lean#L16-L21

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_9c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntegralOffPrimesMatrixStepEntryData
import Definitions.hex_e5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrecedingStepDatumIntegralAwayFromLevels
import Definitions.hex_fe.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepKernelDataIntegralAwayFromLevels
import Definitions.hex_e8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemOfPrimeDvdAbsNorm
import Definitions.hex_79.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainLocalDataIntegralOffLevels
import Definitions.hex_63.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicFiniteDatumIntegralOffBadPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.AdInt

theorem P2M_GlobalTheory_TwV_AdInt_norm_le_one_of_isIntegral__2abcaf27948f {C : Type} [NormedField C] [IsUltrametricDist C] {x : C}
    (hx : @IsIntegral ℤ C _ _ (Ring.toIntAlgebra C) x) : ‖x‖ ≤ 1 := by sorry

alias «GlobalTheory».«TwV».«AdInt».«norm_le_one_of_isIntegral'» := P2M_GlobalTheory_TwV_AdInt_norm_le_one_of_isIntegral__2abcaf27948f
