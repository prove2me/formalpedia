-- Prove2me | Theorems.hex_63.hex_17.Thm_UpperTheory_V_SmallClassNumbers_act
-- name    : UpperTheory.V.SmallClassNumbers.act
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:18:45.700624+00:00
-- url     : https://prove2.me/theorems/63170e55-8d36-5c59-8907-40cf31380454
-- title:
--   Small Class Numbers: act
-- statement:
--   The Small Class Numbers construction uses the act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SmallClassNumbers/LenEqZeroIff.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SmallClassNumbers/LenEqZeroIff.lean#L27-L31

import Definitions.hex_2c.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SmallClassNumbers_ClassNumberThree
import Definitions.hex_5a.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SmallClassNumbers_LenEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.SmallClassNumbers
variable (Ω : Type) [Field Ω] [CharZero Ω] (l : ℕ) [Fact l.Prime] (c : Coef l) (e : ℕ)

theorem UpperTheory.V.SmallClassNumbers.act (g : Ω ≃ₐ[ℚ] Ω) (m : QO l c.O) : twist₂ l (chiO ℚ Ω l c.O ^ (-(e : ℤ))) g m = chi Ω l c e g • m := by sorry
