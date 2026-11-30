-- Prove2me | Theorems.hex_a7.hex_fc.Thm_GlobalTheory_BesselFixed_integrable_eFun
-- name    : GlobalTheory.BesselFixed.integrable_eFun
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:09:56.158143+00:00
-- url     : https://prove2.me/theorems/a7fcc405-9865-5ffc-8005-d3d1330b5c26
-- title:
--   Bessel Fixed: integrable e Fun
-- statement:
--   The Bessel Fixed construction uses the integrable e Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNonzeroFixedOfSquareIntegrableBessel.lean#L148-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNonzeroFixedOfSquareIntegrableBessel.lean#L148-L174

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_c0.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsDenseInvariantStatement
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_f7.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiffQuotientBesselMapTendstoStatement
import Definitions.hex_32.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOpNormPowerIntegralLtTopClosedSubgroupStatement
import Definitions.hex_db.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilFormulaBesselUnitaryIntegrableStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_b4.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNonzeroFixedOfSquareIntegrableBessel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal NNReal
open GlobalTheory GlobalTheory.BesselFixed
variable {k r : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem GlobalTheory.BesselFixed.integrable_eFun {σ : Mat k r → (H →L[ℂ] H)} {w : H} {a d : ℝ} {μG : Measure (Mt k r)}
    (h : Std σ w a μG d) (hG : IsClosedSub k r (GG k r)) :
    Integrable (fun g : Mt k r => eFun μG σ w (Matrix.of g)) μG := by sorry
