-- Prove2me | Theorems.hex_8d.hex_13.Thm_P2M_PI_UnitaryGroupMassFormula_BetaModX__Q_isom_d423be486d03
-- name    : P2M_PI_UnitaryGroupMassFormula_BetaModX__Q_isom_d423be486d03
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:37:48.863856+00:00
-- url     : https://prove2.me/theorems/8d135da3-640a-5132-9093-63f6da735509
-- title:
--   P2 M PI Unitary Group Mass Formula Beta Mod X  Q isom d423be486d03: P2 M PI Unitary Group Mass Formula Beta Mod X  Q isom d423be486d03
-- statement:
--   The P2 M PI Unitary Group Mass Formula Beta Mod X  Q isom d423be486d03 construction uses the P2 M PI Unitary Group Mass Formula Beta Mod X  Q isom d423be486d03 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/MapEqOfIff.lean#L72-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/MapEqOfIff.lean#L72-L83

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

theorem P2M_PI_UnitaryGroupMassFormula_BetaModX__Q_isom_d423be486d03 {T' : E} (F' : LFlag S r T') (γ : S.V ≃ₗ[E] S.V) (hU : ∀ v, γ v ∈ Uo F' ↔ v ∈ Uo F')
    (hX : ∀ v, γ v ∈ Xsp F' ↔ v ∈ Xsp F') (hiso : ∀ x y, S.hT (γ x) (γ y) = S.hT x y)
    (hz : γ F'.fl.z = F'.fl.z) (c : E) : γQ F' γ hU hX ∈ Formalism.HermitianLatticesTheory.isom (hQ F' c) := by sorry

alias «PI».«UnitaryGroupMassFormula».«BetaModX».«γQ_isom» := P2M_PI_UnitaryGroupMassFormula_BetaModX__Q_isom_d423be486d03
