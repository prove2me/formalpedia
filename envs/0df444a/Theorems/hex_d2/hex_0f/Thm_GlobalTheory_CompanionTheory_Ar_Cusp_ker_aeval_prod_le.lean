-- Prove2me | Theorems.hex_d2.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ker_aeval_prod_le
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.ker_aeval_prod_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:25:08.203546+00:00
-- url     : https://prove2.me/theorems/d20fcfd4-fa25-5aa6-a044-a4741379fa98
-- title:
--   Cusp: ker aeval prod le
-- statement:
--   The Cusp construction uses the ker aeval prod le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AbelianPartHeightLinear.lean#L54-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AbelianPartHeightLinear.lean#L54-L69

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_4d.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormalizedDegreeOrthogonalSumStatement
import Definitions.hex_fd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_PCanonicalFiltration
import Definitions.hex_1d.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DegreeTopEqArithDegree
import Definitions.hex_3e.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_PInteriorDichotomy
import Definitions.hex_34.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ClearDenominatorsLattice
import Definitions.hex_2c.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AbelianPartHeightLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open NumberField GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights Polynomial

theorem GlobalTheory.CompanionTheory.Ar.Cusp.ker_aeval_prod_le {L V : Type} [Field L] [AddCommGroup V] [Module L V] (T : Module.End L V) (S : Finset L) :
    LinearMap.ker (aeval T (∏ c ∈ S, (X - C c))) ≤ ⨆ c ∈ S, Module.End.eigenspace T c := by sorry
