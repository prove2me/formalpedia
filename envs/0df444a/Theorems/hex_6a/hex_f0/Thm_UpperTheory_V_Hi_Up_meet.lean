-- Prove2me | Theorems.hex_6a.hex_f0.Thm_UpperTheory_V_Hi_Up_meet
-- name    : UpperTheory.V.Hi.Up.meet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:36:01.830144+00:00
-- url     : https://prove2.me/theorems/6af0c722-8e4b-5ebf-8283-dc5090e22761
-- title:
--   Up: meet
-- statement:
--   The Up construction uses the meet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/UpOperatorEigenvalues/MemOrdC.lean#L97-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/UpOperatorEigenvalues/MemOrdC.lean#L97-L116

import Definitions.hex_d2.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_CoefficientRepTrivialOnUnramified
import Definitions.hex_91.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_UOpNat
import Definitions.hex_f8.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_UOpMul
import Definitions.hex_fc.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_UpOperatorEigenvalues_MemOrdC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CuspRep UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.Up

theorem UpperTheory.V.Hi.Up.meet {I M : Type} [Finite I] [AddCommGroup M] [Module ℂ M] (S : I → Set (Module.End ℂ M)) (C : I → Submodule ℂ M)
    (Y : Submodule ℂ M) (hY : Y ≠ ⊥) (hYS : ∀ j, ∀ φ ∈ S j, ∀ y ∈ Y, φ y ∈ Y)
    (hC : ∀ i j, i ≠ j → ∀ φ ∈ S j, ∀ y ∈ C i, φ y ∈ C i)
    (hZ : ∀ j (Z : Submodule ℂ M), Z ≤ Y → Z ≠ ⊥ → (∀ φ ∈ S j, ∀ y ∈ Z, φ y ∈ Z) → Z ⊓ C j ≠ ⊥) :
    ∃ F ∈ Y, F ≠ 0 ∧ ∀ i, F ∈ C i := by sorry
