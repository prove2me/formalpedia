-- Prove2me | Theorems.hex_b5.hex_ab.Thm_GlobalTheory_JetIntegral_jetFun_eq
-- name    : GlobalTheory.JetIntegral.jetFun_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T19:10:05.248006+00:00
-- url     : https://prove2.me/theorems/b5ab5401-2ac6-5ce5-a899-560450df6e42
-- title:
--   Jet Integral: jet Fun eq
-- statement:
--   The Jet Integral construction uses the jet Fun eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidModelSectionJetEvaluation.lean#L387-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidModelSectionJetEvaluation.lean#L387-L401

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_35.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidModelSectionJetEvaluation
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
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

theorem GlobalTheory.JetIntegral.jetFun_eq (hy : IsTangent y) {L : LB G.left} {i₀ : L.ι} (hi : ⊤ ≤ eSec G ⁻¹ᵁ L.U i₀) (c₀ : K) {r : ℕ}
    (b : Fin r → L.Sec) (k : ℕ) (c : Fin r → K) :
    jetFun y i₀ c₀ b k c = c₀⁻¹ * jetVal y k (L.U i₀) ((secComb G.hom c b).f i₀) := by sorry
