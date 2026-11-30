-- Prove2me | Theorems.hex_b7.hex_90.Thm_P2M_GlobalTheory_RootExch_phI_diff__647b0ec1cf94
-- name    : P2M_GlobalTheory_RootExch_phI_diff__647b0ec1cf94
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:23:48.274486+00:00
-- url     : https://prove2.me/theorems/b790cbd7-7eab-4e85-b85a-49ce3d834b8f
-- title:
--   P2 M Global Theory Root Exch ph I diff  647b0ec1cf94: P2 M Global Theory Root Exch ph I diff  647b0ec1cf94
-- statement:
--   The P2 M Global Theory Root Exch ph I diff  647b0ec1cf94 construction uses the P2 M Global Theory Root Exch ph I diff  647b0ec1cf94 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhIUnionTrans.lean#L309-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhIUnionTrans.lean#L309-L312

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b9.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PatternGroupSubgroupOrderCharacterStatement
import Definitions.hex_77.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotypicTraceEqOfOneDoubleCosetStatement
import Definitions.hex_6f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhIUnionTrans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.RootExch
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
variable {k s i : ℕ}

theorem P2M_GlobalTheory_RootExch_phI_diff__647b0ec1cf94 (h1 : 1 ≤ i) {q : Fin N} (hq : (i < s ∧ (q : ℕ) = i) ∨ (i = s ∧ (q : ℕ) = s + k))
    (a b : Fin N) : (phI k s (i - 1) a b ∧ ¬ phI k s i a b) ↔ (IsW k s a ∧ b = q) := by sorry

alias «GlobalTheory».«RootExch».«phI_diff₂» := P2M_GlobalTheory_RootExch_phI_diff__647b0ec1cf94
