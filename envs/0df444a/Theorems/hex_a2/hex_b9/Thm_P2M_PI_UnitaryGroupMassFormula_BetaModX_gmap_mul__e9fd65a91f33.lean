-- Prove2me | Theorems.hex_a2.hex_b9.Thm_P2M_PI_UnitaryGroupMassFormula_BetaModX_gmap_mul__e9fd65a91f33
-- name    : P2M_PI_UnitaryGroupMassFormula_BetaModX_gmap_mul__e9fd65a91f33
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:09:38.334934+00:00
-- url     : https://prove2.me/theorems/a2b9d682-fc6a-4aaf-b142-049fd56c6abe
-- title:
--   P2 M PI Unitary Group Mass Formula Beta Mod X gmap mul  e9fd65a91f33: P2 M PI Unitary Group Mass Formula Beta Mod X gmap mul  e9fd65a91f33
-- statement:
--   The P2 M PI Unitary Group Mass Formula Beta Mod X gmap mul  e9fd65a91f33 construction uses the P2 M PI Unitary Group Mass Formula Beta Mod X gmap mul  e9fd65a91f33 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/MapEqOfIff.lean#L154-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/MapEqOfIff.lean#L154-L160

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

theorem P2M_PI_UnitaryGroupMassFormula_BetaModX_gmap_mul__e9fd65a91f33 {T' : E} (F' : LFlag S r T') (a b : Qt F' ≃ₗ[E] Qt F') (L : Submodule (𝓞 E) (Qt F')) :
    Formalism.HermitianLatticesTheory.gmap (a * b) L = Formalism.HermitianLatticesTheory.gmap a (Formalism.HermitianLatticesTheory.gmap b L) := by sorry

alias «PI».«UnitaryGroupMassFormula».«BetaModX».«gmap_mul'» := P2M_PI_UnitaryGroupMassFormula_BetaModX_gmap_mul__e9fd65a91f33
