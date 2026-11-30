-- Prove2me | Theorems.hex_64.hex_13.Thm_UpperTheory_Reformulated_B_G5_matIrr_conj
-- name    : UpperTheory.Reformulated.B.G5.matIrr_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:33:44.713538+00:00
-- url     : https://prove2.me/theorems/6413b33f-c7e7-5cd3-8132-2040345005ae
-- title:
--   G5: mat Irr conj
-- statement:
--   The G5 construction uses the mat Irr conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsTerMore.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsTerMore.lean#L32-L38

import Mathlib
import Definitions.hex_dd.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BaseRepGL3NormalisedOfPsiEqOne
import Definitions.hex_29.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTerMore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.G5.matIrr_conj :
    ∀ {G R : Type} [inst : Group G] [inst_1 : CommRing R] {m : ℕ}
    {U : Subgroup G} {a a' : G → Matrix (Fin m) (Fin m) R} (h : GL (Fin m) R),
    (∀ g ∈ U, a g = (↑h⁻¹ : Matrix (Fin m) (Fin m) R) * a' g * (↑h : Matrix (Fin m) (Fin m) R)) →
      UpperTheory.V.U3.MatIrr U a → UpperTheory.V.U3.MatIrr U a' := by sorry
