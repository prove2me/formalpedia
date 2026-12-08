-- Prove2me | Theorems.hex_c9.hex_85.Thm_GlobalTheory_T_abs_splitCentre_exponent_le_of_conj_mem_compact
-- name    : GlobalTheory.T.abs_splitCentre_exponent_le_of_conj_mem_compact
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T01:29:09.526236+00:00
-- url     : https://prove2.me/theorems/c9859902-0ae0-5614-a3ce-ff1b7a5c0e9d
-- title:
--   T: abs split Centre exponent le of conj mem compact
-- statement:
--   The T construction uses the abs split Centre exponent le of conj mem compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsSplitCentreExponentLeOfConjMemCompactStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsSplitCentreExponentLeOfConjMemCompactStatement.lean#L9-L10

import Mathlib
import Definitions.hex_b2.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsSplitCentreExponentLeOfConjMemCompact
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Definitions.hex_10.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousIntegralInvMulOfLocallyIntegrable
import Definitions.hex_bd.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsSplitCentreExponentLeOfConjMemCompactStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CuspQuot GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.abs_splitCentre_exponent_le_of_conj_mem_compact : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 0 < a → ∀ W : Set (GA E a), IsCompact W → ∃ n₀ : ℕ, ∀ (γ : GL (Fin a) E) (n : ℤ) (g : GA E a), g⁻¹ * (ratGL E a γ * GlobalTheory.UnitaryBC.splitCentre E a 1 ^ n) * g ∈ W → |n| ≤ n₀ := by sorry
