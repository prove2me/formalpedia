-- Prove2me | Theorems.hex_87.hex_94.Thm_UpperTheory_V_ML_kolEx
-- name    : UpperTheory.V.ML.kolEx
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:30:43.256149+00:00
-- url     : https://prove2.me/theorems/8794cdb1-2a2f-577c-985f-f423f2b71f55
-- title:
--   ML: kol Ex
-- statement:
--   The ML construction uses the kol Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PrimitiveFrobeniusFixed/KolEx.lean#L7-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PrimitiveFrobeniusFixed/KolEx.lean#L7-L37

import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_IsAdmissiblePrimeListNil
import Definitions.hex_01.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_GalBasic
import Definitions.hex_e5.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_KolEx
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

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

theorem UpperTheory.V.ML.kolEx :
    ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (M F n a : ℕ) [NeZero M], F * n ≠ 0 → ∀ (ζ : Ω), IsPrimitiveRoot ζ M → ∀ δ : G ℚ Ω, Pows M a δ → ∀ y : Ω, y ≠ 0 → (∀ h ∈ fixMu ℚ Ω (F * n), h y = y) →
    (∀ g ∈ fixMu ℚ Ω F, ∃ z : Ω, (∀ h ∈ fixMu ℚ Ω (F * n), h z = z) ∧ z ^ M = g y / y) → ∃ κ : G ℚ Ω → ZMod M, IsKol M F n ζ δ a y κ := by sorry
