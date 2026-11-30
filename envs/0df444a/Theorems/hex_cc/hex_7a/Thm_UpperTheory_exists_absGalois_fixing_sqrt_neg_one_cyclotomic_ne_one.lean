-- Prove2me | Theorems.hex_cc.hex_7a.Thm_UpperTheory_exists_absGalois_fixing_sqrt_neg_one_cyclotomic_ne_one
-- name    : UpperTheory.exists_absGalois_fixing_sqrt_neg_one_cyclotomic_ne_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:22:08.769968+00:00
-- url     : https://prove2.me/theorems/cc7ac6a2-e82a-5471-a725-e307fcd47920
-- title:
--   Upper Theory: exists abs Galois fixing sqrt neg one cyclotomic ne one
-- statement:
--   The Upper Theory construction uses the exists abs Galois fixing sqrt neg one cyclotomic ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/ExistsAbsGaloisFixingSqrtNegOneCyclotomicNeOne.lean#L21-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/ExistsAbsGaloisFixingSqrtNegOneCyclotomicNeOne.lean#L21-L69

import Definitions.hex_8e.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsHostFrame
import Definitions.hex_a7.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsOnto
import Definitions.hex_c6.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNormalised_a407f4592f87c8cd
import Definitions.hex_4b.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsAbsGaloisFixingSqrtNegOneCyclotomicNeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia Module

theorem UpperTheory.exists_absGalois_fixing_sqrt_neg_one_cyclotomic_ne_one :
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime], l ≠ 2 → ∃ σ : Formalism.ConjugateSelfDual.G ℚ Ω, eta4 Ω σ = 1 ∧ cycMod ℚ Ω l 1 σ ≠ 1 := by sorry
