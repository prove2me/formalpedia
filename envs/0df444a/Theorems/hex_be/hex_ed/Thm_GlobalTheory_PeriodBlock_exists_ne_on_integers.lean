-- Prove2me | Theorems.hex_be.hex_ed.Thm_GlobalTheory_PeriodBlock_exists_ne_on_integers
-- name    : GlobalTheory.PeriodBlock.exists_ne_on_integers
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:52:11.892494+00:00
-- url     : https://prove2.me/theorems/beed6ee8-c31d-5d8e-9fb9-ac3b31eab7b1
-- title:
--   Period Block: exists ne on integers
-- statement:
--   The Period Block construction uses the exists ne on integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodTransformationUnitary.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodTransformationUnitary.lean#L15-L25

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_ee.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodTransformationUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up
noncomputable section
open GlobalTheory GlobalTheory.PeriodBlock
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.PeriodBlock.exists_ne_on_integers {σ σ' : E →+* ℂ} (hne : σ ≠ σ') : ∃ a : 𝓞 E, σ (a : E) ≠ σ' (a : E) := by sorry
