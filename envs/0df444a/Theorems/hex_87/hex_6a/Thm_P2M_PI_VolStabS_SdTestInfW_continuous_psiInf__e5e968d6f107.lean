-- Prove2me | Theorems.hex_87.hex_6a.Thm_P2M_PI_VolStabS_SdTestInfW_continuous_psiInf__e5e968d6f107
-- name    : P2M_PI_VolStabS_SdTestInfW_continuous_psiInf__e5e968d6f107
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:38:51.123719+00:00
-- url     : https://prove2.me/theorems/876a28af-883e-5db8-b326-23fc61a13ef4
-- title:
--   P2 M PI Vol Stab S Sd Test Inf W continuous psi Inf  e5e968d6f107: P2 M PI Vol Stab S Sd Test Inf W continuous psi Inf  e5e968d6f107
-- statement:
--   The P2 M PI Vol Stab S Sd Test Inf W continuous psi Inf  e5e968d6f107 construction uses the P2 M PI Vol Stab S Sd Test Inf W continuous psi Inf  e5e968d6f107 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/SdTestInf.lean#L298-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/SdTestInf.lean#L298-L302

import Mathlib
import Definitions.hex_50.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_SdUniq
import Definitions.hex_5b.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfAll
import Definitions.hex_7b.hex_2a.Def_Lemmata_FunctionAtZero_FZero
import Definitions.hex_bf.hex_49.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_SdTestInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open PI.VolStabS.SdTestInfW
open MeasureTheory Complex Filter Topology
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.AdicCompletionValuation PI.VolFromSW SdUniqW

theorem P2M_PI_VolStabS_SdTestInfW_continuous_psiInf__e5e968d6f107 {F : Type} [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ)
    (hψ : Continuous ψ) : Continuous (psiInf F ψ) := by sorry

alias «PI».«VolStabS».«SdTestInfW».«continuous_psiInf'» := P2M_PI_VolStabS_SdTestInfW_continuous_psiInf__e5e968d6f107
