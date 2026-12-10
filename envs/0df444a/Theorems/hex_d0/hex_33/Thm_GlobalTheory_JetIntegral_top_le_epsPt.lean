-- Prove2me | Theorems.hex_d0.hex_33.Thm_GlobalTheory_JetIntegral_top_le_epsPt
-- name    : GlobalTheory.JetIntegral.top_le_epsPt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T18:53:17.564892+00:00
-- url     : https://prove2.me/theorems/d0330f19-c63c-5f20-90d1-9e12423ded0b
-- title:
--   Jet Integral: top le eps Pt
-- statement:
--   The Jet Integral construction uses the top le eps Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidModelSectionJetEvaluation.lean#L380-L383
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidModelSectionJetEvaluation.lean#L380-L383

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_35.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidModelSectionJetEvaluation
import Theorems.hex_aa.hex_bc.Thm_GlobalTheory_KS_VertFib_top_le_epsPt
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

theorem GlobalTheory.JetIntegral.top_le_epsPt {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] {y : epsR R ⟶ G} (hy : IsTangent y) (k : ℕ)
    {U : G.left.Opens} (h : ⊤ ≤ eSec G ⁻¹ᵁ U) : ⊤ ≤ (epsPt y k).left ⁻¹ᵁ U := by sorry
