-- Prove2me | Theorems.hex_c3.hex_0b.Thm_P2M_UpperTheory_Comparison__zeroFreeOn_of_core_7a998310719b
-- name    : P2M_UpperTheory_Comparison__zeroFreeOn_of_core_7a998310719b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:26:43.345254+00:00
-- url     : https://prove2.me/theorems/c30bff5b-33fa-5014-bb71-f402908b64bb
-- title:
--   P2 M Upper Theory Comparison  zero Free On of core 7a998310719b: P2 M Upper Theory Comparison  zero Free On of core 7a998310719b
-- statement:
--   The P2 M Upper Theory Comparison  zero Free On of core 7a998310719b construction uses the P2 M Upper Theory Comparison  zero Free On of core 7a998310719b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimitiveCosets/WindowInequalityOfArtinInputs.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimitiveCosets/WindowInequalityOfArtinInputs.lean#L27-L32

import Definitions.hex_58.hex_de.Def_Development_AutomorphicArithmetic_PrimitiveCosets_CoreGm
import Definitions.hex_b7.hex_4f.Def_Development_AutomorphicArithmetic_PrimitiveCosets_Imports
import Definitions.hex_af.hex_30.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_TopWin
import Definitions.hex_fc.hex_6d.Def_Development_AutomorphicArithmetic_PrimitiveCosets_WindowInequalityOfArtinInputs
import Theorems.hex_b0.hex_3f.Thm_Deduction_CharacterBalanceMoves_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Comparison₂
open Formalism.HC Formalism.MainNotions Formalism.BasicNotions
variable {Fam : ℝ → Type 1} {core : ∀ {eps : ℝ}, Fam eps → FamCore eps}
  {Tied : ∀ {eps : ℝ}, Fam eps → (eD eL K cHH eK CL x : ℝ) → Prop}

theorem P2M_UpperTheory_Comparison__zeroFreeOn_of_core_7a998310719b {Q : PChar → Prop}
    (h : ∀ {eps : ℝ} (Fm : Fam eps) (eD eL K cHH eK CL x : ℝ), Tied Fm eD eL K cHH eK CL x → FamCoreConstantBounds (core Fm) eD eL K cHH eK x)
    (hW : ∀ ψ, Q ψ → ∃ (Λ : Level) (la : ℝ), ψ ∈ Λ.KEPT ∧ 1 < la ∧ ChebyshevInequalityAtWindowScale @core @Tied la Λ) : ZeroFreeOn Q := by sorry

alias «UpperTheory».«Comparison₂».«zeroFreeOn_of_core» := P2M_UpperTheory_Comparison__zeroFreeOn_of_core_7a998310719b
