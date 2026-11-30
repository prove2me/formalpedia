-- Prove2me | Theorems.hex_9b.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LinPt_sum_normDegree_img_le
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.LinPt.sum_normDegree_img_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:25:11.51043+00:00
-- url     : https://prove2.me/theorems/9b77d5d0-38ee-594a-a7bd-a13dd277d8fe
-- title:
--   Lin Pt: sum norm Degree img le
-- statement:
--   The Lin Pt construction uses the sum norm Degree img le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AbelianPartHeightLinear.lean#L201-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AbelianPartHeightLinear.lean#L201-L212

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
open GlobalTheory.CompanionTheory.Ar.Cusp.LinPt
variable {E L Ψ : Type} [Field E] [NumberField E] [Field L] [NumberField L] [Fintype Ψ] {V : Type} [AddCommGroup V]
  [Module L V] [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V] (A : LinPt E L Ψ V)

theorem GlobalTheory.CompanionTheory.Ar.Cusp.LinPt.sum_normDegree_img_le (hcard : 2 * Fintype.card Ψ = Module.finrank ℚ E) :
    ∑ s, A.Bq.normDegree (A.img s) ≤ A.Bq.normDegree ⊤ := by sorry
