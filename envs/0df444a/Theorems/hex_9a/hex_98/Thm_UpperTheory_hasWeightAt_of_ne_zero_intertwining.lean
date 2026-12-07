-- Prove2me | Theorems.hex_9a.hex_98.Thm_UpperTheory_hasWeightAt_of_ne_zero_intertwining
-- name    : UpperTheory.hasWeightAt_of_ne_zero_intertwining
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:14:43.919268+00:00
-- url     : https://prove2.me/theorems/9a98c77f-0cf1-5c39-a339-a6f3e01c0336
-- title:
--   Upper Theory: has Weight At of ne zero intertwining
-- statement:
--   The Upper Theory construction uses the has Weight At of ne zero intertwining property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/HasWeightAtOfNeZeroIntertwining.lean#L15-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/HasWeightAtOfNeZeroIntertwining.lean#L15-L45

import Mathlib
import Definitions.hex_72.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NontrivialOfNeBot
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightEqOfFinitePartNeBot
import Definitions.hex_ac.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFiniteStatement
import Definitions.hex_4b.hex_0a.Def_Development_AutomorphicArithmetic_DivisorFrames_HasWeightAtOfNeZeroIntertwining
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU

theorem UpperTheory.hasWeightAt_of_ne_zero_intertwining :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (ι : Type) [Fintype ι] (emb : ι → (E →+* ℂ)), Function.Injective (fun τ => InfinitePlace.mk (emb τ)) →
        ∀ (lam : ι → DomWeight n) (π : Submodule ℂ (UA E n → ℂ)) (f : Formalism.L2.DIV.VV ℂ lam →ₗ[ℂ] (UA E n → ℂ)), f ≠ 0 → (∀ v, f v ∈ π) →
        (∀ x ∈ infU E n, ∀ v, f (Formalism.L2.DIV.rhoK lam (fun τ => cEmb (emb τ) x) v) = RU E n x (f v)) →
        ∀ τ, HasWeightAt π (emb τ) (lam τ) := by sorry
