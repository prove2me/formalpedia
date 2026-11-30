-- Prove2me | Theorems.hex_80.hex_ca.Thm_P2M_PI_UnitaryGroupMassFormula_BetaModX__U_coe_ffea1d258ac1
-- name    : P2M_PI_UnitaryGroupMassFormula_BetaModX__U_coe_ffea1d258ac1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:07:17.99663+00:00
-- url     : https://prove2.me/theorems/80ca8426-2338-5556-8dce-61515159da86
-- title:
--   P2 M PI Unitary Group Mass Formula Beta Mod X  U coe ffea1d258ac1: P2 M PI Unitary Group Mass Formula Beta Mod X  U coe ffea1d258ac1
-- statement:
--   The P2 M PI Unitary Group Mass Formula Beta Mod X  U coe ffea1d258ac1 construction uses the P2 M PI Unitary Group Mass Formula Beta Mod X  U coe ffea1d258ac1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/MapEqOfIff.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/MapEqOfIff.lean#L43-L44

import Mathlib
import Definitions.hex_ec.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_HQTracePos
import Definitions.hex_93.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_MapEqOfIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaModX
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem P2M_PI_UnitaryGroupMassFormula_BetaModX__U_coe_ffea1d258ac1 {T' : E} (F' : LFlag S r T') (γ : S.V ≃ₗ[E] S.V) (hU : ∀ v, γ v ∈ Uo F' ↔ v ∈ Uo F')
    (a : Uo F') : (γU F' γ hU a : S.V) = γ a := by sorry

alias «PI».«UnitaryGroupMassFormula».«BetaModX».«γU_coe» := P2M_PI_UnitaryGroupMassFormula_BetaModX__U_coe_ffea1d258ac1
