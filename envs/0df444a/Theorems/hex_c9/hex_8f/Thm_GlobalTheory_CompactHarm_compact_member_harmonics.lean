-- Prove2me | Theorems.hex_c9.hex_8f.Thm_GlobalTheory_CompactHarm_compact_member_harmonics
-- name    : GlobalTheory.CompactHarm.compact_member_harmonics
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:17:57.574323+00:00
-- url     : https://prove2.me/theorems/c98f4900-53da-5bfc-800f-5857abc8093b
-- title:
--   Compact Harm: compact member harmonics
-- statement:
--   The Compact Harm construction uses the compact member harmonics property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockFirstActionMatrixUnitEq.lean#L219-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockFirstActionMatrixUnitEq.lean#L219-L338

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLineMatrixKroneckerRightFactor
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm
open GlobalTheory GlobalTheory.CompactHarm
variable {m k l : ℕ}

theorem GlobalTheory.CompactHarm.compact_member_harmonics : ∀ (m k l : ℕ) (μ : Ix m 0 → ℚ) (μ' : Ix k l → ℚ), (JointShape m 0 k l μ μ' → Module.finrank ℂ ↥(hwSub (fockAct1 m 0 k l) μ ⊓ hwSub (fockAct2 m 0 k l) μ' ⊓ Submodule.span ℂ (harm1 m 0 k l)) = 1) ∧ (∀ P ∈ hwSub (fockAct1 m 0 k l) μ ⊓ hwSub (fockAct2 m 0 k l) μ' ⊓ Submodule.span ℂ (harm1 m 0 k l), P ≠ 0 → (∃ d : ℕ, (d : ℚ) = degW (cPair k l) μ ∧ P ∈ homog (Ix m 0 × Ix k l) d) ∧ ∃ a b : List ℤ, (∀ v ∈ a, 0 < v) ∧ (∀ v ∈ b, v < 0) ∧ a.length + b.length ≤ m ∧ a.length ≤ k ∧ b.length ≤ l ∧ shiftNu (cPair k l) μ = ofBlocks (pad a (m - a.length - b.length) b) [] ∧ shiftNu (cPair m 0) μ' = ofBlocks (pad a (k - a.length) []) (pad [] (l - b.length) b)) := by sorry
