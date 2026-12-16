-- Prove2me | Theorems.hex_be.hex_b0.Thm_GlobalTheory_ShFam_Imm_wm_mul_wi
-- name    : GlobalTheory.ShFam.Imm.wm_mul_wi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:30:43.737958+00:00
-- url     : https://prove2.me/theorems/beb0ee46-ddd6-52a0-bac4-19f181e8929c
-- title:
--   Imm: wm mul wi
-- statement:
--   The Imm construction uses the wm mul wi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartDerivativeInjective.lean#L79-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartDerivativeInjective.lean#L79-L95

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_71.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvaluationHolomorphicOnFramesStatement
import Definitions.hex_43.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MatrixFamilyCriticalRowsStatement
import Definitions.hex_4d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodTransformationUnitaryStatement
import Definitions.hex_9d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeBasisDeterminantUnitStatement
import Definitions.hex_1f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameMoebiusRowRelationStatement
import Definitions.hex_25.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformizedFamilyChartIndexStatement
import Definitions.hex_21.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartDerivativeInjective
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Imm
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {j : ℕ} (hj : j ≤ r) (ψ : X.Ψ)

theorem GlobalTheory.ShFam.Imm.wm_mul_wi {c₀ c : Fin r → Fin r → E} (h₀ : IsUnit (Matrix.of fun m l => ψ.1 (c₀ l m) : Matrix (Fin r) (Fin r) ℂ).det)
    (h : IsUnit (Matrix.of fun m l => ψ.1 (c l m) : Matrix (Fin r) (Fin r) ℂ).det) :
    IsUnit (wm X hj ψ c * wi X hj ψ c₀) ∧ (c = c₀ → wm X hj ψ c * wi X hj ψ c₀ = 1) := by sorry
