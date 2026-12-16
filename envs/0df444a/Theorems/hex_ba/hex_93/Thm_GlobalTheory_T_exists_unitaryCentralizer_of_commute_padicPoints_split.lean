-- Prove2me | Theorems.hex_ba.hex_93.Thm_GlobalTheory_T_exists_unitaryCentralizer_of_commute_padicPoints_split
-- name    : GlobalTheory.T.exists_unitaryCentralizer_of_commute_padicPoints_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:42:13.62523+00:00
-- url     : https://prove2.me/theorems/ba93c968-e858-53eb-b477-088e4f015476
-- title:
--   T: exists unitary Centralizer of commute padic Points split
-- statement:
--   The T construction uses the exists unitary Centralizer of commute padic Points split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryCentralizerOfCommutePadicPointsSpliStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryCentralizerOfCommutePadicPointsSpliStatement.lean#L7-L8

import Mathlib
import Definitions.hex_89.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryCentralizerOfCommutePadicPointsSpli
import Mathlib
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_1d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryCentralizerOfCommutePadicPointsSpliStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.TorCls
open scoped TensorProduct Classical

theorem GlobalTheory.T.exists_unitaryCentralizer_of_commute_padicPoints_split : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (β : G.Cˣ), sh G β = β → ∀ (y₀ : grp G β) (c : Gr G 1), c * toP1 G β y₀ = toP1 G β y₀ * c → ∃ z : (ℚ_[p] ⊗[ℚ] G.C)ˣ × ℚ_[p]ˣ, InT G ℚ_[p] β (((y₀ : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C) z ∧ psiP G z = c := by sorry
