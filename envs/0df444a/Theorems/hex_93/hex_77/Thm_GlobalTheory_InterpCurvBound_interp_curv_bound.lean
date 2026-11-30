-- Prove2me | Theorems.hex_93.hex_77.Thm_GlobalTheory_InterpCurvBound_interp_curv_bound
-- name    : GlobalTheory.InterpCurvBound.interp_curv_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:04:36.712321+00:00
-- url     : https://prove2.me/theorems/9377341e-9661-594d-9fba-c53d634ca4eb
-- title:
--   Interp Curv Bound: interp curv bound
-- statement:
--   The Interp Curv Bound construction uses the interp curv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedMetricCurvatureBound.lean#L40-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedMetricCurvatureBound.lean#L40-L108

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_b8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernCurvatureHermitianFormulaStatement
import Definitions.hex_a8.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedConnectionDifferenceStatement
import Definitions.hex_96.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdbarFormInterpolatedHermitianStatement
import Definitions.hex_ea.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormConstantFormulaStatement
import Definitions.hex_8e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormDichotomyStatement
import Definitions.hex_ae.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolationPositiveFrameStatement
import Definitions.hex_d0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedMetricCurvatureBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.InterpCurvBound

theorem GlobalTheory.InterpCurvBound.interp_curv_bound : ∀ {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n] {Cμ C₀ C₂ C₃ K : ℝ} {U : Set (ι → ℂ)} {H₀ H : (ι → ℂ) → Matrix n n ℂ} {r s : (ι → ℂ) → ℝ} {G : (ι → ℂ) → Matrix ι ι ℂ}, IsPosFrame U H₀ → IsPosFrame U H → (∀ z ∈ U, 1 < r z) → ContDiffOn ℝ ∞ s U → (∀ z ∈ U, (G z).PosSemidef) → PowComparable U r Cμ H₀ H → OneFormBound U H₀ G (fun z ξ => conn H z ξ - conn H₀ z ξ) C₂ → TwoFormBound U H G (curv H) C₃ → TwoFormBound U H₀ G (curv H₀) C₀ → (0 ≤ Cμ → WeightBound K Cμ U r s G) → TwoFormBound U (interp H₀ H s) G (curv (interp H₀ H s)) (2 * (|C₀| + |C₃| + 2 * C₂ ^ 2 + 4 * |K| + 3 * K ^ 2)) := by sorry
