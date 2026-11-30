-- Prove2me | Theorems.hex_6a.hex_8f.Thm_P2M_PI_UnitaryGroupMassFormula_BetaModX__Q_Lb_9886f528997c
-- name    : P2M_PI_UnitaryGroupMassFormula_BetaModX__Q_Lb_9886f528997c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:20:39.959368+00:00
-- url     : https://prove2.me/theorems/6a8f6f31-f6bd-5f88-b3e1-eeea1dabaad2
-- title:
--   P2 M PI Unitary Group Mass Formula Beta Mod X  Q Lb 9886f528997c: P2 M PI Unitary Group Mass Formula Beta Mod X  Q Lb 9886f528997c
-- statement:
--   The P2 M PI Unitary Group Mass Formula Beta Mod X  Q Lb 9886f528997c construction uses the P2 M PI Unitary Group Mass Formula Beta Mod X  Q Lb 9886f528997c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/MapEqOfIff.lean#L125-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/MapEqOfIff.lean#L125-L152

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

theorem P2M_PI_UnitaryGroupMassFormula_BetaModX__Q_Lb_9886f528997c {T' : E} (F' : LFlag S r T') (Λ : Submodule (𝓞 E) S.V) (γ : S.V ≃ₗ[E] S.V)
    (hU : ∀ v, γ v ∈ Uo F' ↔ v ∈ Uo F') (hX : ∀ v, γ v ∈ Xsp F' ↔ v ∈ Xsp F') (hA : IsAutLam S Λ γ) :
    Formalism.HermitianLatticesTheory.gmap (γQ F' γ hU hX) (Lb F' Λ) = Lb F' Λ := by sorry

alias «PI».«UnitaryGroupMassFormula».«BetaModX».«γQ_Lb» := P2M_PI_UnitaryGroupMassFormula_BetaModX__Q_Lb_9886f528997c
