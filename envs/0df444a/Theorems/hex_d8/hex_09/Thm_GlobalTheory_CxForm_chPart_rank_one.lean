-- Prove2me | Theorems.hex_d8.hex_09.Thm_GlobalTheory_CxForm_chPart_rank_one
-- name    : GlobalTheory.CxForm.chPart_rank_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T19:24:54.028815+00:00
-- url     : https://prove2.me/theorems/d809bb53-e704-5984-8999-545aaba4ac8c
-- title:
--   Cx Form: ch Part rank one
-- statement:
--   The Cx Form construction uses the ch Part rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernCharacterLineBundleExp.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernCharacterLineBundleExp.lean#L16-L20

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_e2.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondChernDegreeFubiniStudyLine
import Definitions.hex_29.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernCharacterLineBundleExp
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
open CategoryTheory AlgebraicGeometry MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory
open GlobalTheory GlobalTheory.CxForm

theorem GlobalTheory.CxForm.chPart_rank_one (j : ℕ) : chPart 1 j =
    ((j.factorial : ℚ)⁻¹) • (⟨esymm (Fin 1) ℚ 1, esymm_isSymmetric _ _ 1⟩ : symmetricSubalgebra (Fin 1) ℚ) ^ j := by sorry
