-- Prove2me | Theorems.hex_c7.hex_b6.Thm_GlobalTheory_CurvInterp_Block_bounds_pullback
-- name    : GlobalTheory.CurvInterp.Block.bounds_pullback
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:16:19.805724+00:00
-- url     : https://prove2.me/theorems/c7b6c53a-2a8e-531e-868e-29a8595be12c
-- title:
--   Block: bounds pullback
-- statement:
--   The Block construction uses the bounds pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockModelPosFrameBound.lean#L246-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockModelPosFrameBound.lean#L246-L267

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_3e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareMetricBoundPuncturedPolydiscStatement
import Definitions.hex_80.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartBoundsOfSchurLemW
import Definitions.hex_8c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeMetricGramMatrixLocalHolomorphicImPart
import Definitions.hex_1b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionMatrixGramOperatorNormLe
import Definitions.hex_e0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulInvMulPosSemidefUniformBound
import Definitions.hex_c5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurComplementBlockQuadraticLowerBound
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_bb.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockModelPosFrameBound
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Matrix Filter Topology GlobalTheory.HermFrame
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CurvInterp GlobalTheory.CurvInterp.Block
variable {e g q : ℕ} {V : Set (Fin e → ℂ)} {G : (Fin e → ℂ) → Matrix (Fin e) (Fin e) ℂ}

theorem GlobalTheory.CurvInterp.Block.bounds_pullback {n : ℕ} {W : Set (Fin n → ℂ)} {Y : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ}
    {G' : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ} {φ : (Fin e → ℂ) → Fin n → ℂ} {C D : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D)
    (hV : IsOpen V) (hG : ∀ z ∈ V, (G z).PosSemidef) (hY : ∀ w ∈ W, MContDiffAt ∞ Y w)
    (h1 : OneFormBound W (fun _ => 1) G' (conn Y) C) (h2 : TwoFormBound W Y G' (curv Y) C)
    (hφ : ∀ z ∈ V, AnalyticAt ℂ φ z) (hW : ∀ z ∈ V, φ z ∈ W)
    (hS : ∀ z ∈ V, ∀ w, gnorm (G' (φ z)) (fderiv ℂ φ z w) ≤ D * gnorm (G z) w) :
    IsPosFrame V (fun x => Y (φ x)) ∧ OneFormBound V (fun _ => 1) G (conn fun x => Y (φ x)) (C * D ^ 2) ∧
      TwoFormBound V (fun x => Y (φ x)) G (curv fun x => Y (φ x)) (C * D ^ 2) := by sorry
