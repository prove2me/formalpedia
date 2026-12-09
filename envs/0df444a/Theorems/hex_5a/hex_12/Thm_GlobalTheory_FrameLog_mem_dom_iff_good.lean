-- Prove2me | Theorems.hex_5a.hex_12.Thm_GlobalTheory_FrameLog_mem_dom_iff_good
-- name    : GlobalTheory.FrameLog.mem_dom_iff_good
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T17:18:46.55136+00:00
-- url     : https://prove2.me/theorems/5a12f072-76e3-5d8f-9c53-5c4876b6ee23
-- title:
--   Frame Log: mem dom iff good
-- statement:
--   The Frame Log construction uses the mem dom iff good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsInvariantLogarithm.lean#L325-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsInvariantLogarithm.lean#L325-L342

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_86.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfB
import Definitions.hex_bf.hex_12.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPf
import Definitions.hex_65.hex_f9.Def_ReciprocityTheory_SemistableReduction_ShareDetA
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantLogarithm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul mat hermC sgn)
open ReciprocityTheory.ChartRestriction.G
open scoped ComplexOrder
open GlobalTheory GlobalTheory.FrameLog
variable {N : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (X : Data E N)

theorem GlobalTheory.FrameLog.mem_dom_iff_good {x : Frame X.Ψ N} : x ∈ X.dom ↔ ∀ τ, Good X τ (mat x τ) := by sorry
