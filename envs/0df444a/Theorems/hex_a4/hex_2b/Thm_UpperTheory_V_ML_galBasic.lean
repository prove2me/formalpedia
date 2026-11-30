-- Prove2me | Theorems.hex_a4.hex_2b.Thm_UpperTheory_V_ML_galBasic
-- name    : UpperTheory.V.ML.galBasic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:15:16.479076+00:00
-- url     : https://prove2.me/theorems/a42b9a4b-bea1-5c1a-91f6-455cd1f4b5bc
-- title:
--   ML: gal Basic
-- statement:
--   The ML construction uses the gal Basic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PrimitiveFrobeniusFixed/GalBasic.lean#L49-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PrimitiveFrobeniusFixed/GalBasic.lean#L49-L111

import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_IsAdmissiblePrimeListNil
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_a7.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsOnto
import Definitions.hex_01.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_GalBasic
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Odd UpperTheory.V.Stick UpperTheory.V.ML
open scoped nonZeroDivisors Pointwise

theorem UpperTheory.V.ML.galBasic :
    ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (N : ℕ), N ≠ 0 →
    (fixMu ℚ Ω N).Normal ∧ IsOpen (fixMu ℚ Ω N : Set (G ℚ Ω)) ∧ (∀ g h : G ℚ Ω, g * h * g⁻¹ * h⁻¹ ∈ fixMu ℚ Ω N) ∧
    (∀ b : (ZMod N)ˣ, ∃ g : G ℚ Ω, Lifts N b g) ∧ (∀ g : G ℚ Ω, ∃ b : (ZMod N)ˣ, Lifts N b g) ∧
    (∀ (x : Ω), (∀ g ∈ fixMu ℚ Ω N, g x = x) → ∀ g h : G ℚ Ω, g (h x) = h (g x)) ∧
    (∀ (x : Ω), (∀ g ∈ fixMu ℚ Ω N, g x = x) → ∀ h : G ℚ Ω, ∀ g ∈ fixMu ℚ Ω N, g (h x) = h x) ∧
    (∀ (x : Ω), (∀ g ∈ fixMu ℚ Ω N, g x = x) → ∀ (k : ℕ) (g h : G ℚ Ω), Pows N k g → Pows N k h → g x = h x) ∧
    (∀ (M : ℕ), M ∣ N → fixMu ℚ Ω N ≤ fixMu ℚ Ω M) ∧
    ∀ (b c : (ZMod N)ˣ) (g h : G ℚ Ω), Lifts N b g → Lifts N c h → Lifts N (b * c) (g * h) ∧ Lifts N b⁻¹ g⁻¹ ∧ (b = c ↔ g⁻¹ * h ∈ fixMu ℚ Ω N) := by sorry
