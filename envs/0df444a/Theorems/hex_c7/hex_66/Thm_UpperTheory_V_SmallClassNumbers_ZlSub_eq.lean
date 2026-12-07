-- Prove2me | Theorems.hex_c7.hex_66.Thm_UpperTheory_V_SmallClassNumbers_ZlSub_eq
-- name    : UpperTheory.V.SmallClassNumbers.ZlSub_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:21.84726+00:00
-- url     : https://prove2.me/theorems/c766f1a3-c007-5481-bbce-56833a4c9a4c
-- title:
--   Small Class Numbers: Zl Sub eq
-- statement:
--   The Small Class Numbers construction uses the Zl Sub eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SmallClassNumbers/LenEqZeroIff.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SmallClassNumbers/LenEqZeroIff.lean#L12-L13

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

theorem UpperTheory.V.SmallClassNumbers.ZlSub_eq (l : ℕ) [Fact l.Prime] : ZlSub l = (1 : Submodule ℤ_[l] ℚ_[l]) := by sorry
