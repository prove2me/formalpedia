-- Prove2me | Theorems.hex_79.hex_4d.Thm_GlobalTheory_JetIntegral_topCoeff_mul_valR
-- name    : GlobalTheory.JetIntegral.topCoeff_mul_valR
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T19:09:59.92904+00:00
-- url     : https://prove2.me/theorems/794dd00b-c3e6-5edb-b7a2-6128438145e0
-- title:
--   Jet Integral: top Coeff mul val R
-- statement:
--   The Jet Integral construction uses the top Coeff mul val R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidModelSectionJetEvaluation.lean#L411-L417
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidModelSectionJetEvaluation.lean#L411-L417

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_35.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidModelSectionJetEvaluation
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
open GlobalTheory GlobalTheory.JetIntegral
open GlobalTheory.Points
variable {K : Type} [Field K] {G : Over (Sp K)} [GrpObj G] {y : epsR K ⟶ G}

theorem GlobalTheory.JetIntegral.topCoeff_mul_valR [IsCommMonObj G] (hy : IsTangent y) {U : G.left.Opens} (hU : ⊤ ≤ eSec G ⁻¹ᵁ U)
    (f : Γ(G.left, U)) {i : ℕ} (h : ∀ k < i, jetVal y k U f = 0) (u : EpsAlg K i) :
    topCoeff K i (u * valR (epsPt y i).left U f) = aug K i u * jetVal y i U f := by sorry
