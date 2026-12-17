-- Prove2me | Theorems.hex_89.hex_8f.Thm_GlobalTheory_HermFrame_conn_sum_bound_on_compact
-- name    : GlobalTheory.HermFrame.conn_sum_bound_on_compact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:21:38.177486+00:00
-- url     : https://prove2.me/theorems/898fbca4-e559-5f5a-8770-f0e6f24b9c16
-- title:
--   Herm Frame: conn sum bound on compact
-- statement:
--   The Herm Frame construction uses the conn sum bound on compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConnectionFormCompactBound.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConnectionFormCompactBound.lean#L8-L17

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_fe.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivEntryContinuousOn
import Definitions.hex_97.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionFormCompactBound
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

theorem GlobalTheory.HermFrame.conn_sum_bound_on_compact : ∀ (e n : ℕ) (U K : Set (Fin e → ℂ)) (H₀ : (Fin e → ℂ) → Matrix (Fin n) (Fin n) ℂ), GlobalTheory.HermFrame.IsPosFrame U H₀ → IsCompact K → K ⊆ U → ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ K, ∀ ξ : Fin e → ℂ, ∑ a, ∑ b, ‖GlobalTheory.HermFrame.conn H₀ z ξ a b‖ ≤ B * ‖ξ‖ := by sorry
