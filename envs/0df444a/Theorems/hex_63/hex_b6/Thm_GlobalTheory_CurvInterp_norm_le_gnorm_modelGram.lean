-- Prove2me | Theorems.hex_63.hex_b6.Thm_GlobalTheory_CurvInterp_norm_le_gnorm_modelGram
-- name    : GlobalTheory.CurvInterp.norm_le_gnorm_modelGram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:55:12.310125+00:00
-- url     : https://prove2.me/theorems/63b61b68-fe2f-5646-bddc-3c68339aca29
-- title:
--   Curv Interp: norm le gnorm model Gram
-- statement:
--   The Curv Interp construction uses the norm le gnorm model Gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormLeModelGramNorm.lean#L35-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormLeModelGramNorm.lean#L35-L57

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_4d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeModelGramNorm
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
noncomputable section
open GlobalTheory GlobalTheory.CurvInterp

theorem GlobalTheory.CurvInterp.norm_le_gnorm_modelGram : ∀ (e m : ℕ) (σ : Fin m → Option (Fin e)) (z : Fin e → ℂ),
    z ∈ punct σ (1 / 2) → ∀ ξ : Fin e → ℂ, ‖ξ‖ ≤ GlobalTheory.HermFrame.gnorm (modelGram σ z) ξ := by sorry
