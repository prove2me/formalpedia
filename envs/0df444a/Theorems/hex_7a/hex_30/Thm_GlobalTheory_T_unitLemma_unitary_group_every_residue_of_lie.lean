-- Prove2me | Theorems.hex_7a.hex_30.Thm_GlobalTheory_T_unitLemma_unitary_group_every_residue_of_lie
-- name    : GlobalTheory.T.unitLemma_unitary_group_every_residue_of_lie
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:13:14.680426+00:00
-- url     : https://prove2.me/theorems/7a300bdf-8dff-52c5-987b-254450b7b606
-- title:
--   T: unit Lemma unitary group every residue of lie
-- statement:
--   The T construction uses the unit Lemma unitary group every residue of lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitLemmaUnitaryGroupEveryResidueOfLieStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitLemmaUnitaryGroupEveryResidueOfLieStatement.lean#L6-L7

import Mathlib
import Definitions.hex_80.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLemmaUnitaryGroupEveryResidueOfLie
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_70.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLemmaUnitaryGroupEveryResidueOfLieStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitLemma_unitary_group_every_residue_of_lie : UnitLemmaLie → ∀ (K : UQ) (B₁ B₂ : InvAlg K), B₁.g * B₁.σ B₁.g = 1 → B₂.g * B₂.σ B₂.g = 1 → (B₁.P * B₂.P).Separable → InvAlg.Identity B₁ B₂ := by sorry
