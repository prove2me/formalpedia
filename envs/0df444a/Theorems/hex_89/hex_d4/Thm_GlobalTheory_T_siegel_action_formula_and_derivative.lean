-- Prove2me | Theorems.hex_89.hex_d4.Thm_GlobalTheory_T_siegel_action_formula_and_derivative
-- name    : GlobalTheory.T.siegel_action_formula_and_derivative
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T19:29:48.26429+00:00
-- url     : https://prove2.me/theorems/89d453ae-2b09-5d34-ac18-3b888f47280d
-- title:
--   T: siegel action formula and derivative
-- statement:
--   The T construction uses the siegel action formula and derivative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelActionFormulaAndDerivativeStatement.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelActionFormulaAndDerivativeStatement.lean#L15-L16

import Mathlib
import Definitions.hex_f4.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionFormulaAndDerivative
import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
import Definitions.hex_68.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionFormulaAndDerivativeStatement
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.siegel_action_formula_and_derivative : ∀ (g : ℕ) (A X : Matrix (Fin g) (Fin g) ℝ), IsUnit A → X.IsSymm → ∃ γ : GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.Sp g, ∀ s v : symMat g, actB γ s = symPart (A.map (fun t : ℝ => (t : ℂ)) * tauU s * (A.map (fun t : ℝ => (t : ℂ)))ᵀ + X.map (fun t : ℝ => (t : ℂ))) ∧ fderiv ℂ (actB γ) s v = symPart (A.map (fun t : ℝ => (t : ℂ)) * tauU v * (A.map (fun t : ℝ => (t : ℂ)))ᵀ) := by sorry
