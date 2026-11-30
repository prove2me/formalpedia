-- Prove2me | Theorems.hex_50.hex_ad.Thm_P2M_PI_VolStabSW_SdTestInfW_pairHerm_add_right__b2d376f96e9a
-- name    : P2M_PI_VolStabSW_SdTestInfW_pairHerm_add_right__b2d376f96e9a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T14:00:28.515807+00:00
-- url     : https://prove2.me/theorems/50ad463d-33d0-5d50-8ba9-8f193b2b9d90
-- title:
--   P2 M PI Vol Stab SW Sd Test Inf W pair Herm add right  b2d376f96e9a: P2 M PI Vol Stab SW Sd Test Inf W pair Herm add right  b2d376f96e9a
-- statement:
--   The P2 M PI Vol Stab SW Sd Test Inf W pair Herm add right  b2d376f96e9a construction uses the P2 M PI Vol Stab SW Sd Test Inf W pair Herm add right  b2d376f96e9a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/SdTestInf.lean#L261-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/SdTestInf.lean#L261-L264

import Mathlib
import Definitions.hex_40.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_SdUniq
import Definitions.hex_11.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensInfAll
import Definitions.hex_24.hex_43.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_GradedPowerSeriesLemmas
import Definitions.hex_fd.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_SdTestInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
open PI.VolStabSW.SdTestInfW
open MeasureTheory Complex Filter Topology
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.AdicCompletionValuation PI.VolFromSW SdUniqW
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]

theorem P2M_PI_VolStabSW_SdTestInfW_pairHerm_add_right__b2d376f96e9a (σ : E →ₐ[F] E) (n : ℕ) (S T U : HermR R σ n) :
    pairHerm R σ n S (T + U) = pairHerm R σ n S T + pairHerm R σ n S U := by sorry

alias «PI».«VolStabSW».«SdTestInfW».«pairHerm_add_right'» := P2M_PI_VolStabSW_SdTestInfW_pairHerm_add_right__b2d376f96e9a
