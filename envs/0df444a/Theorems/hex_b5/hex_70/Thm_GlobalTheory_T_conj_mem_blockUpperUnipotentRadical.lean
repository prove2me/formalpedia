-- Prove2me | Theorems.hex_b5.hex_70.Thm_GlobalTheory_T_conj_mem_blockUpperUnipotentRadical
-- name    : GlobalTheory.T.conj_mem_blockUpperUnipotentRadical
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:29:04.153633+00:00
-- url     : https://prove2.me/theorems/b5706760-215b-54e6-9c88-e8cc1a5c1a0c
-- title:
--   T: conj mem block Upper Unipotent Radical
-- statement:
--   The T construction uses the conj mem block Upper Unipotent Radical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjMemBlockUpperUnipotentRadicalStatement.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjMemBlockUpperUnipotentRadicalStatement.lean#L9-L11

import Mathlib
import Definitions.hex_98.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMemBlockUpperUnipotentRadical
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ce.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockParOpp
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPartMul
import Definitions.hex_ba.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMemBlockUpperUnipotentRadicalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.conj_mem_blockUpperUnipotentRadical : ∀ (K : Type) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι] (a b : ℕ) (e : ι ≃ Fin a ⊕ Fin b),
  ∀ p ∈ GlobalTheory.OrbDesc.blockPar (K := K) e, ∀ n ∈ GlobalTheory.OrbDesc.blockUni e, p * n * p⁻¹ ∈ GlobalTheory.OrbDesc.blockUni e := by sorry
