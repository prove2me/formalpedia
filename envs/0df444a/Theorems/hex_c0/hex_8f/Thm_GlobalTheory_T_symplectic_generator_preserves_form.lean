-- Prove2me | Theorems.hex_c0.hex_8f.Thm_GlobalTheory_T_symplectic_generator_preserves_form
-- name    : GlobalTheory.T.symplectic_generator_preserves_form
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:35:06.858975+00:00
-- url     : https://prove2.me/theorems/c08f9f2e-7080-5e1a-9039-4c3c14a9fb35
-- title:
--   T: symplectic generator preserves form
-- statement:
--   The T construction uses the symplectic generator preserves form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticGeneratorPreservesFormStatement.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticGeneratorPreservesFormStatement.lean#L8-L12

import Mathlib
import Definitions.hex_8f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticGeneratorPreservesForm
import Mathlib
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
import Definitions.hex_70.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticGeneratorPreservesFormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.symplectic_generator_preserves_form : ∀ (F : Type) [Field F] (κ : Type) [Fintype κ] [DecidableEq κ] (g : Matrix (κ ⊕ κ) (κ ⊕ κ) F),
    g ∈ Submonoid.closure (GlobalTheory.AdelicSvN.gens F κ) →
    (∀ v w : κ ⊕ κ → F, ((g *ᵥ v) ∘ Sum.inl) ⬝ᵥ ((g *ᵥ w) ∘ Sum.inr) - ((g *ᵥ w) ∘ Sum.inl) ⬝ᵥ ((g *ᵥ v) ∘ Sum.inr) =
      (v ∘ Sum.inl) ⬝ᵥ (w ∘ Sum.inr) - (w ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inr)) ∧ Function.Surjective fun v : κ ⊕ κ → F => g *ᵥ v := by sorry
