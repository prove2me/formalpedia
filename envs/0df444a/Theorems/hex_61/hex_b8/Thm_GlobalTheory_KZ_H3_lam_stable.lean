-- Prove2me | Theorems.hex_61.hex_b8.Thm_GlobalTheory_KZ_H3_lam_stable
-- name    : GlobalTheory.KZ.H3.lam_stable
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:39:01.938657+00:00
-- url     : https://prove2.me/theorems/61b87966-7b51-5014-beb1-ddf70553989d
-- title:
--   H3: lam stable
-- statement:
--   The H3 construction uses the lam stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerPotentialSpanHeckeLetterStable.lean#L48-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerPotentialSpanHeckeLetterStable.lean#L48-L62

import Mathlib
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_bd.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerPotentialRelationLinearHeckeStableStatement
import Definitions.hex_d4.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerPotentialSpanHeckeLetterStable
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
noncomputable section
open GlobalTheory.KZ.H3 GlobalTheory.KZ.H3.LamStab

theorem GlobalTheory.KZ.H3.lam_stable : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (N l : ℕ) [Fact l.Prime]
    {E : Type} [Field E] [Algebra ℤ_[l] E] (T : Letter) (p : (E ⊗[ℤ_[l]] X.Fn l) × (ℂ → MvPolynomial (Fin 2) E)),
    p ∈ H3.abelian₂ X l E → (X.opV N l E T p.1, opL E N l T p.2) ∈ H3.abelian₂ X l E := by sorry
