-- Prove2me | Theorems.hex_7f.hex_6a.Thm_GlobalTheory_FischerParts_fischer_parts
-- name    : GlobalTheory.FischerParts.fischer_parts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T10:18:29.514238+00:00
-- url     : https://prove2.me/theorems/7f6a2a5e-8388-555e-acfc-fb998a124629
-- title:
--   Fischer Parts: fischer parts
-- statement:
--   The Fischer Parts construction uses the fischer parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerDecompositionFockNoncompactParts.lean#L40-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerDecompositionFockNoncompactParts.lean#L40-L79

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerDecompositionFockNoncompactParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.FischerParts

theorem GlobalTheory.FischerParts.fischer_parts : ∀ (p q r s d : ℕ), (homog (Ix p q × Ix r s) (d + 2) = (homog (Ix p q × Ix r s) (d + 2) ⊓ Submodule.span ℂ (harm2 p q r s)) ⊔ Submodule.span ℂ {R | ∃ Q ∈ homog (Ix p q × Ix r s) d, ∃ Z : Mat p q, IsPC Z ∧ R = plusPart (fockAct1 p q r s Z) Q}) ∧ (homog (Ix p q × Ix r s) (d + 2) = (homog (Ix p q × Ix r s) (d + 2) ⊓ Submodule.span ℂ (harm1 p q r s)) ⊔ Submodule.span ℂ {R | ∃ Q ∈ homog (Ix p q × Ix r s) d, ∃ Z : Mat r s, IsPC Z ∧ R = plusPart (fockAct2 p q r s Z) Q}) ∧ (homog (Ix p q × Ix r s) (d + 2) = (homog (Ix p q × Ix r s) (d + 2) ⊓ Submodule.span ℂ (jointHarm p q r s)) ⊔ Submodule.span ℂ {R | ∃ Q ∈ homog (Ix p q × Ix r s) d, (∃ Z : Mat p q, IsPC Z ∧ R = plusPart (fockAct1 p q r s Z) Q) ∨ ∃ Z : Mat r s, IsPC Z ∧ R = plusPart (fockAct2 p q r s Z) Q}) := by sorry
