-- Prove2me | Theorems.hex_9e.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_exists_smul_mem_of_span
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.exists_smul_mem_of_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:25:11.871679+00:00
-- url     : https://prove2.me/theorems/9e6e8330-b8e7-59bc-a27a-bd005db60c20
-- title:
--   Cusp: exists smul mem of span
-- statement:
--   The Cusp construction uses the exists smul mem of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AbelianPartHeightLinear.lean#L145-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AbelianPartHeightLinear.lean#L145-L147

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
variable {L V : Type} [Field L] [NumberField L] [AddCommGroup V] [Module L V] [Module (𝓞 L) V]
  [IsScalarTower (𝓞 L) L V]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.exists_smul_mem_of_span {Λ : Submodule (𝓞 L) V} (h : Submodule.span L (Λ : Set V) = ⊤) (p : V) :
    ∃ b : 𝓞 L, b ≠ 0 ∧ b • p ∈ Λ := by sorry
