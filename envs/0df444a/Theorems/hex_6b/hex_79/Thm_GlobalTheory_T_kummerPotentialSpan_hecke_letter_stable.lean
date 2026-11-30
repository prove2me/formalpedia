-- Prove2me | Theorems.hex_6b.hex_79.Thm_GlobalTheory_T_kummerPotentialSpan_hecke_letter_stable
-- name    : GlobalTheory.T.kummerPotentialSpan_hecke_letter_stable
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:55:30.474906+00:00
-- url     : https://prove2.me/theorems/6b79cd26-89fd-48ab-9220-4eae1c5e4fd6
-- title:
--   T: kummer Potential Span hecke letter stable
-- statement:
--   The T construction uses the kummer Potential Span hecke letter stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerPotentialSpanHeckeLetterStableStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerPotentialSpanHeckeLetterStableStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d4.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerPotentialSpanHeckeLetterStable
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_68.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerPotentialSpanHeckeLetterStableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kummerPotentialSpan_hecke_letter_stable : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (N l : ℕ) [Fact l.Prime] {E : Type} [Field E] [Algebra ℤ_[l] E] (T : Letter) (p : (E ⊗[ℤ_[l]] X.Fn l) × (ℂ → MvPolynomial (Fin 2) E)), p ∈ H3.abelian₂ X l E → (X.opV N l E T p.1, opL E N l T p.2) ∈ H3.abelian₂ X l E := by sorry
