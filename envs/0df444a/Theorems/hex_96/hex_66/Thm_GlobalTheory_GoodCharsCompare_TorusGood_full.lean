-- Prove2me | Theorems.hex_96.hex_66.Thm_GlobalTheory_GoodCharsCompare_TorusGood_full
-- name    : GlobalTheory.GoodCharsCompare.TorusGood.full
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:30:25.071136+00:00
-- url     : https://prove2.me/theorems/966613c6-465d-507a-b8dc-1775d7ef1104
-- title:
--   Torus Good: full
-- statement:
--   The Torus Good construction uses the full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodFamilyOfRealised.lean#L78-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodFamilyOfRealised.lean#L78-L91

import Mathlib
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_57.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFamilyOfRealised
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodCharsCompare
open Polynomial NumberField Formalism.CyclotomicNorms Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues Formalism.MainNotions.PrimeDegreeVariant
variable {g : ℕ} [Fact g.Prime] {P : Type} {r m : ℕ}

theorem GlobalTheory.GoodCharsCompare.TorusGood.full (H : CuspidalCharacterFormula) {ι : P → (Fbar g)ˣ →* ℂˣ} {ω : P → Fbar g →*₀ ℂ}
    (hι : ∀ v, Function.Injective (ι v))
    (hω : ∀ v, Function.Injective (ω v)) {η : P → Fin m → (ZMod g)ˣ → ℂ} {η' : P → Fin m × Bool → (ZMod g)ˣ → ℂ}
    (ht : ∀ v j, η' v (j, true) = η v j) (hf : ∀ v j, η' v (j, false) = fun z => (η v j z)⁻¹)
    {τ : P → GL (Fin r) (ZMod g) → ℂ} (h : TorusGood ι η' τ) : FullGood ω η τ := by sorry
