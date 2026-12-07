-- Prove2me | Theorems.hex_a8.hex_f7.Thm_UpperTheory_V_SmallClassNumbers_QO_eq
-- name    : UpperTheory.V.SmallClassNumbers.QO_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:47.330252+00:00
-- url     : https://prove2.me/theorems/a8f74c65-cd05-58bd-80d8-e3621e444f4d
-- title:
--   Small Class Numbers: QO eq
-- statement:
--   The Small Class Numbers construction uses the QO eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SmallClassNumbers/LenEqZeroIff.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SmallClassNumbers/LenEqZeroIff.lean#L9-L10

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

theorem UpperTheory.V.SmallClassNumbers.QO_eq (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [Algebra ℤ_[l] O] :
    QO l O = (O ⊗[ℤ_[l]] (ℚ_[l] ⧸ ZlSub l)) := by sorry
