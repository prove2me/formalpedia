-- Prove2me | Theorems.hex_53.hex_d8.Thm_UpperTheory_V_KT_mink3
-- name    : UpperTheory.V.KT.mink3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:20:08.514227+00:00
-- url     : https://prove2.me/theorems/53d8ebc1-7426-4cfd-825d-a8872d111e88
-- title:
--   KT: mink3
-- statement:
--   The KT construction uses the mink3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Mink3.lean#L8-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Mink3.lean#L8-L41

import Mathlib
import Definitions.hex_ed.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Torsfree
import Definitions.hex_0a.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Cardsep
import Definitions.hex_78.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Mink3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder

theorem UpperTheory.V.KT.mink3 :
    ∀ (R : Type) [Ring R] [Module.Free ℤ R] [Module.Finite ℤ R] (H : Subgroup Rˣ), Finite H →
    Nat.card H ≤ 3 ^ Module.finrank ℤ R := by sorry
