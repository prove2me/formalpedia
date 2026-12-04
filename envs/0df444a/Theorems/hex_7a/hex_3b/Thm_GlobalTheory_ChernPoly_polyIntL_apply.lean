-- Prove2me | Theorems.hex_7a.hex_3b.Thm_GlobalTheory_ChernPoly_polyIntL_apply
-- name    : GlobalTheory.ChernPoly.polyIntL_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:07:17.122372+00:00
-- url     : https://prove2.me/theorems/7a3b5928-e301-5756-aaeb-a753b75cb08b
-- title:
--   Chern Poly: poly Int L apply
-- statement:
--   The Chern Poly construction uses the poly Int L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolyIntEqZeroOfIsHomogeneous.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolyIntEqZeroOfIsHomogeneous.lean#L50-L51

import Mathlib
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_51.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyIntEqZeroOfIsHomogeneous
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
open MvPolynomial ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.ChernPoly
variable {e : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {X : Type*} [TopologicalSpace X]

theorem GlobalTheory.ChernPoly.polyIntL_apply (A : FinHolAtlas e X) (P : ι → LocPot X) (g : X → ℝ)
    (F : MvPolynomial ι ℝ) : polyIntL A P g F = polyInt A P F g := by sorry

attribute [defeq] GlobalTheory.ChernPoly.polyIntL_apply
