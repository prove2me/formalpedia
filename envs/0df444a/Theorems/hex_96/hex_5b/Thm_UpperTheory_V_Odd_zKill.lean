-- Prove2me | Theorems.hex_96.hex_5b.Thm_UpperTheory_V_Odd_zKill
-- name    : UpperTheory.V.Odd.zKill
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:10:36.999818+00:00
-- url     : https://prove2.me/theorems/965b2e61-c290-593c-965c-9fa4217f8356
-- title:
--   Odd: z Kill
-- statement:
--   The Odd construction uses the z Kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/ZKill.lean#L9-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/ZKill.lean#L9-L31

import Definitions.hex_21.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZeroMemUnrHom
import Definitions.hex_86.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ResKill
import Definitions.hex_48.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_TotKill
import Definitions.hex_e8.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_NearLevel
import Definitions.hex_c4.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ContinuousToTorsionBounded
import Definitions.hex_b7.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZKill
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd

theorem UpperTheory.V.Odd.zKill :
    ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (D : LData E Ω l) (e : ℕ) (N : ℕ) [NeZero N] (ρ : (ZMod N)ˣ →* (E ≃ₐ[ℚ] E)), IsCycAct Ω N ρ → 1 ≤ e → Procyc E Ω l → l ∣ N → ∀ (a : ℕ) (ha : a.Coprime N), Odd a → ∃ z : MonoidAlgebra ℤ_[l] (Gq ρ), IsInt l z (yEl (e + 1) a ha (piQ ρ)⁻¹) ∧ ∀ x ∈ Sha D (e : ℤ), (actRep D (e : ℤ) ρ).asAlgebraHom z (N.totient • x) = 0 := by sorry
