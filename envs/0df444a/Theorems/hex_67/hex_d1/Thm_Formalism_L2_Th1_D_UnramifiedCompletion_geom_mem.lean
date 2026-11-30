-- Prove2me | Theorems.hex_67.hex_d1.Thm_Formalism_L2_Th1_D_UnramifiedCompletion_geom_mem
-- name    : Formalism.L2.Th1.D.UnramifiedCompletion.geom_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T22:11:16.324559+00:00
-- url     : https://prove2.me/theorems/67d17ffe-e337-4400-98ea-637f59607d59
-- title:
--   Unramified Completion: geom mem
-- statement:
--   The Unramified Completion construction uses the geom mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/ExistsUnitFactorizationBounded.lean#L131-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/ExistsUnitFactorizationBounded.lean#L131-L134

import Definitions.hex_35.hex_90.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_RingAFacts
import Definitions.hex_39.hex_c5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormRingALe
import Definitions.hex_fc.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ExistsUnitFactorizationBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Filter Topology
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.DworkPowerSeriesWeights (Unram)
open UnramifiedCompletion
open Formalism.L2.Th1.D.UnramifiedCompletion
variable {l : ℕ} [hl : Fact l.Prime]

theorem Formalism.L2.Th1.D.UnramifiedCompletion.geom_mem {w : ℂ_[l]} (hw : w ∈ ringB l) (h : ‖w‖ < 1) : (1 - w)⁻¹ ∈ ringB l := by sorry
