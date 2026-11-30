-- Prove2me | Theorems.hex_b3.hex_32.Thm_GlobalTheory_ModularLattice_HasModular_scale
-- name    : GlobalTheory.ModularLattice.HasModular.scale
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:00:12.466479+00:00
-- url     : https://prove2.me/theorems/b33229a8-ce97-4ef2-a0d3-64346882e871
-- title:
--   Has Modular: scale
-- statement:
--   The Has Modular construction uses the scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfSmul.lean#L265-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfSmul.lean#L265-L309

import Mathlib
import Definitions.hex_4d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulInvolEqOfFixed
import Definitions.hex_e5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.ModularLattice
variable {E : Type} [Field E] [NumberField E]
variable {d : ℕ}
variable {σ : E →+* E} {h : (Fin d → E) → (Fin d → E) → E}

theorem GlobalTheory.ModularLattice.HasModular.scale (hσ : ∀ x, σ (σ x) = x) (hadd : ∀ y x x', h y (x + x') = h y x + h y x')
    (hsm : ∀ y (a : E) x, h y (a • x) = a * h y x) (hsy : ∀ x y, h y x = σ (h x y))
    {A b b' : FractionalIdeal (𝓞 E)⁰ E} (hb : b ≠ 0) (hb' : ∀ z, z ∈ b' ↔ σ z ∈ b) (hA : HasModular h A) :
    HasModular h (A * b * b') := by sorry
