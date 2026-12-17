-- Prove2me | Theorems.hex_5c.hex_57.Thm_GlobalTheory_CurvInterp_opNorm_le_entries
-- name    : GlobalTheory.CurvInterp.opNorm_le_entries
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:59:54.735305+00:00
-- url     : https://prove2.me/theorems/5c57d17e-4018-52fb-869c-def21e29c1de
-- title:
--   Curv Interp: op Norm le entries
-- statement:
--   The Curv Interp construction uses the op Norm le entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneFormBoundConnectionDifference.lean#L20-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneFormBoundConnectionDifference.lean#L20-L37

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_06.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosDefContinuousCompactNormEquivStatement
import Definitions.hex_a2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeModelGramNormStatement
import Definitions.hex_e5.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionFormCompactBoundStatement
import Definitions.hex_f7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureCompactBoundStatement
import Definitions.hex_a6.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionDifference
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.CurvInterp
open scoped ComplexOrder
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.CurvInterp
open GlobalTheory.HermFrame

theorem GlobalTheory.CurvInterp.opNorm_le_entries {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} {c C : ℝ} (hc : 0 < c)
    (hC : 0 ≤ C) (hb : ∀ v : Fin n → ℂ, c * ‖v‖ ≤ gnorm H v ∧ gnorm H v ≤ C * ‖v‖)
    (M : Matrix (Fin n) (Fin n) ℂ) : opNorm H H M ≤ C / c * ∑ a, ∑ b, ‖M a b‖ := by sorry
