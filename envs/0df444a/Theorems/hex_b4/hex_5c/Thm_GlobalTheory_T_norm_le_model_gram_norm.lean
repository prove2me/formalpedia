-- Prove2me | Theorems.hex_b4.hex_5c.Thm_GlobalTheory_T_norm_le_model_gram_norm
-- name    : GlobalTheory.T.norm_le_model_gram_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:28:18.258482+00:00
-- url     : https://prove2.me/theorems/b45cfd1d-05a4-51d5-a621-913538c0ec6d
-- title:
--   T: norm le model gram norm
-- statement:
--   The T construction uses the norm le model gram norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormLeModelGramNormStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormLeModelGramNormStatement.lean#L9-L10

import Mathlib
import Definitions.hex_4d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeModelGramNorm
import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_a2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeModelGramNormStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_le_model_gram_norm : ∀ (e m : ℕ) (σ : Fin m → Option (Fin e)) (z : Fin e → ℂ), z ∈ punct σ (1 / 2) → ∀ ξ : Fin e → ℂ, ‖ξ‖ ≤ GlobalTheory.HermFrame.gnorm (modelGram σ z) ξ := by sorry
