-- Prove2me | Theorems.hex_ca.hex_0d.Thm_UpperTheory_V_Odd_Z1_H1_qz_twist_l_power_torsion
-- name    : UpperTheory.V.Odd.Z1_H1_qz_twist_l_power_torsion
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:28:56.467472+00:00
-- url     : https://prove2.me/theorems/ca0d4282-dd71-4b95-9f88-e69faf974029
-- title:
--   Odd: Z1 H1 qz twist l power torsion
-- statement:
--   The Odd construction uses the Z1 H1 qz twist l power torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/ContinuousToTorsionBounded.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/ContinuousToTorsionBounded.lean#L19-L29

import Definitions.hex_21.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZeroMemUnrHom
import Definitions.hex_f7.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_QzBasic
import Definitions.hex_c4.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ContinuousToTorsionBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd

theorem UpperTheory.V.Odd.Z1_H1_qz_twist_l_power_torsion :
    ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (D : LData E Ω l) (e : ℤ), (∀ z : Z1 (qzTw D e), ∃ r : ℕ, ∀ g, (l : ℤ_[l]) ^ r • z.1 g = 0) ∧ ∀ x : H1 (qzTw D e), ∃ r : ℕ, (l : ℤ_[l]) ^ r • x = 0 := by sorry
