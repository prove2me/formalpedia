-- Prove2me | Theorems.hex_97.hex_54.Thm_PositivityTheory_Xgn_CharZeroFreeModule_equiv_of_chi_eq
-- name    : PositivityTheory.Xgn.CharZeroFreeModule.equiv_of_chi_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:51:32.886707+00:00
-- url     : https://prove2.me/theorems/975458e1-9672-47a2-a0a6-334d396c6da1
-- title:
--   Char Zero Free Module: equiv of chi eq
-- statement:
--   The Char Zero Free Module construction uses the equiv of chi eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/CharZeroFreeModule.lean#L105-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/CharZeroFreeModule.lean#L105-L134

import Mathlib
import Definitions.hex_30.hex_34.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharZeroFreeModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.CharZeroFreeModule
open Polynomial

theorem PositivityTheory.Xgn.CharZeroFreeModule.equiv_of_chi_eq {k : Type} [Field k]
    (n : ℕ) : ∀ (M N : Type) [AddCommGroup M] [Module k M] [Module k[X] M]
    [IsScalarTower k k[X] M] [FiniteDimensional k M] [IsSemisimpleModule k[X] M]
    [AddCommGroup N] [Module k N] [Module k[X] N]
    [IsScalarTower k k[X] N] [FiniteDimensional k N] [IsSemisimpleModule k[X] N],
    Module.finrank k M = n → chi k M = chi k N → Nonempty (M ≃ₗ[k[X]] N) := by sorry
