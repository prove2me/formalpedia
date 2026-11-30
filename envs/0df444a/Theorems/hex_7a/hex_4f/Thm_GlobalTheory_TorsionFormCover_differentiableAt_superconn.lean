-- Prove2me | Theorems.hex_7a.hex_4f.Thm_GlobalTheory_TorsionFormCover_differentiableAt_superconn
-- name    : GlobalTheory.TorsionFormCover.differentiableAt_superconn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:42:10.93634+00:00
-- url     : https://prove2.me/theorems/7a4fd8a8-d47d-57a6-9e3d-fb35e2d07690
-- title:
--   Torsion Form Cover: differentiable At superconn
-- statement:
--   The Torsion Form Cover construction uses the differentiable At superconn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SetIntegralFinsetSumOfPeriodic.lean#L60-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SetIntegralFinsetSumOfPeriodic.lean#L60-L66

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_e7.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteQuotientOfIsLatLeStatement
import Definitions.hex_ac.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIntegralRatioStatement
import Definitions.hex_60.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIntegralFinsetSumStatement
import Definitions.hex_b6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralZeroOfTwistedPeriodicStatement
import Definitions.hex_ab.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSectionTwistDecompositionStatement
import Definitions.hex_f3.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnFinsetLinearStatement
import Definitions.hex_83.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtSuperconnFibreStatement
import Definitions.hex_09.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralFinsetSumOfPeriodic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionFormCover

theorem GlobalTheory.TorsionFormCover.differentiableAt_superconn {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {g n : ℕ} {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} {h : Pt E g → ℝ}
    (hτ : IsPeriodMap B τ) (hh : ContDiffOn ℝ ∞ h (cov B g)) (hpos : ∀ P ∈ cov B g, 0 < h P)
    (β : Fin n → E) (u : ℝ) (f : (Fin g → ℂ) → Ext (n + n + g)) (hf : ContDiff ℝ ∞ f)
    (b : E) (hb : b ∈ B) (z : Fin g → ℂ) :
    DifferentiableAt ℝ (superconn τ h β u fun P => f P.2) (b, z) := by sorry
