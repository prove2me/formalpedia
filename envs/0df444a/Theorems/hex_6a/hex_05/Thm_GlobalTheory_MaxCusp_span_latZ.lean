-- Prove2me | Theorems.hex_6a.hex_05.Thm_GlobalTheory_MaxCusp_span_latZ
-- name    : GlobalTheory.MaxCusp.span_latZ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:43:00.917952+00:00
-- url     : https://prove2.me/theorems/6a05c4fc-2d4f-5127-8303-971ad81a372e
-- title:
--   Max Cusp: span lat Z
-- statement:
--   The Max Cusp construction uses the span lat Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsLZBasis.lean#L185-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsLZBasis.lean#L185-L212

import Mathlib
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Definitions.hex_b2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsHermOfMemLZ
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Module ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ} (X : Data E r)
open FourierCoefficientLattice

theorem GlobalTheory.MaxCusp.span_latZ {g : ℕ} (hg : 0 < g) :
    Submodule.span ℝ (latZ X d g : Set (hermSub X.Ψ d)) = ⊤ := by sorry
