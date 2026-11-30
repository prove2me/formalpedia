-- Prove2me | Theorems.hex_d8.hex_66.Thm_GlobalTheory_MaxCusp_herm_comb_self
-- name    : GlobalTheory.MaxCusp.herm_comb_self
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:55:45.645474+00:00
-- url     : https://prove2.me/theorems/d866f5e3-7ef7-54e0-bb8f-87f51fd4305d
-- title:
--   Max Cusp: herm comb self
-- statement:
--   The Max Cusp construction uses the herm comb self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsMaximalMemSpan.lean#L46-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsMaximalMemSpan.lean#L46-L53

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

theorem GlobalTheory.MaxCusp.herm_comb_self {G : Matrix (Fin r) (Fin r) E} {u : Fin d → Fin r → E}
    (hu : ∀ i k, herm G (u i) (u k) = 0) (a : Fin d → E) :
    herm G (∑ i, a i • u i) (∑ i, a i • u i) = 0 := by sorry
