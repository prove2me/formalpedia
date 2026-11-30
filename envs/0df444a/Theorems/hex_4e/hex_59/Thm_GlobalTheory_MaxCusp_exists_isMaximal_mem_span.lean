-- Prove2me | Theorems.hex_4e.hex_59.Thm_GlobalTheory_MaxCusp_exists_isMaximal_mem_span
-- name    : GlobalTheory.MaxCusp.exists_isMaximal_mem_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:10:43.615407+00:00
-- url     : https://prove2.me/theorems/4e596b90-b7c9-5c15-9229-b05a883c82f6
-- title:
--   Max Cusp: exists is Maximal mem span
-- statement:
--   The Max Cusp construction uses the exists is Maximal mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsMaximalMemSpan.lean#L91-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsMaximalMemSpan.lean#L91-L95

import Mathlib
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HyperbolicFlagDataBasePoint
import Definitions.hex_b0.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntegerRingSmulMemSubmodule
import Definitions.hex_d2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsMaximalMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.TorusFourier
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ}

theorem GlobalTheory.MaxCusp.exists_isMaximal_mem_span (X : Data E r) {ξ : Fin r → E} (hξ : herm X.Gm ξ ξ = 0) :
    ∃ (d : ℕ) (u : Fin d → Fin r → E), IsMaximal X u ∧ ξ ∈ Submodule.span E (Set.range u) := by sorry
