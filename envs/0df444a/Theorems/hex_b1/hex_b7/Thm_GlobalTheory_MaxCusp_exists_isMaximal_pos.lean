-- Prove2me | Theorems.hex_b1.hex_b7.Thm_GlobalTheory_MaxCusp_exists_isMaximal_pos
-- name    : GlobalTheory.MaxCusp.exists_isMaximal_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:50:56.605158+00:00
-- url     : https://prove2.me/theorems/b1b76a50-7d7c-5ae7-9da3-3a63f5e72763
-- title:
--   Max Cusp: exists is Maximal pos
-- statement:
--   The Max Cusp construction uses the exists is Maximal pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsMaximalMemSpan.lean#L97-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsMaximalMemSpan.lean#L97-L105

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

theorem GlobalTheory.MaxCusp.exists_isMaximal_pos : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsCMField E)
    (X : DataX E 2) (d : ℕ) (u : Fin d → Fin 2 → E),
    X.dom.Nonempty ∧ 0 < d ∧ IsMaximal X.toData u := by sorry
