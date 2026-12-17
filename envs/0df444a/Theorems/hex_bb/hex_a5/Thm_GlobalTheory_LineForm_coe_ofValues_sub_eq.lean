-- Prove2me | Theorems.hex_bb.hex_a5.Thm_GlobalTheory_LineForm_coe_ofValues_sub_eq
-- name    : GlobalTheory.LineForm.coe_ofValues_sub_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:18:54.668894+00:00
-- url     : https://prove2.me/theorems/bba530e8-6640-548b-a933-639103a11727
-- title:
--   Line Form: coe of Values sub eq
-- statement:
--   The Line Form construction uses the coe of Values sub eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFrameFormNormSqEq.lean#L109-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFrameFormNormSqEq.lean#L109-L114

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_10.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagOmegaFormSqZero
import Definitions.hex_42.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFrameFormNormSqEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
open scoped ComplexOrder
open GlobalTheory.HermFrame Filter Topology ComplexConjugate
open GlobalTheory GlobalTheory.LineForm

theorem GlobalTheory.LineForm.coe_ofValues_sub_eq {n : ℕ} {α β γ δ : ReciprocityTheory.L2DbarEstimates.V n → ReciprocityTheory.L2DbarEstimates.V n → ℂ}
    (h : ∀ ξ η, α ξ η = β ξ η + (γ ξ η + δ ξ η)) :
    ((ofValues α : Ev n) : Alt n) - ((ofValues β : Ev n) : Alt n) =
      ((ofValues γ : Ev n) : Alt n) + ((ofValues δ : Ev n) : Alt n) := by sorry
