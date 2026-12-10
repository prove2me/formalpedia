-- Prove2me | Theorems.hex_78.hex_6e.Thm_GlobalTheory_JetIntegral_spOver_tangent
-- name    : GlobalTheory.JetIntegral.spOver_tangent
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T18:53:32.002141+00:00
-- url     : https://prove2.me/theorems/786ec5bf-9967-5dc1-bc36-62e0ec952e33
-- title:
--   Jet Integral: sp Over tangent
-- statement:
--   The Jet Integral construction uses the sp Over tangent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidModelSectionJetEvaluation.lean#L198-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidModelSectionJetEvaluation.lean#L198-L208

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
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G]
  {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra R A] [Algebra R B] [Algebra R C]

theorem GlobalTheory.JetIntegral.spOver_tangent {y : epsR R ⟶ G} (hy : IsTangent y) (ψ : DualNumber R →ₐ[R] B) (h : ψ DualNumber.eps = 0) :
    spOver ψ ≫ y = 1 := by sorry
