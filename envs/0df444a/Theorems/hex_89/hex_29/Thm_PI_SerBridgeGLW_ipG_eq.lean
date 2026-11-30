-- Prove2me | Theorems.hex_89.hex_29.Thm_PI_SerBridgeGLW_ipG_eq
-- name    : PI.SerBridgeGLW.ipG_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T18:29:03.586235+00:00
-- url     : https://prove2.me/theorems/8929cfe5-77ff-4f96-b046-7f01e66b56e3
-- title:
--   Ser Bridge GLW: ip G eq
-- statement:
--   The Ser Bridge GLW construction uses the ip G eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IrreducibleCharacterSeries/CharacterEqOfRepIso.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IrreducibleCharacterSeries/CharacterEqOfRepIso.lean#L22-L25

import Definitions.hex_33.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IrreducibleCharacterSeries_IrrCharIff
import Definitions.hex_17.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IrreducibleCharacterSeries_CharacterEqOfRepIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial CategoryTheory Formalism.IrreducibleCountingLemmas.TYPES Formalism.L2.NT
open PI PI.SerBridgeGLW
variable {G : Type} [Group G] [Fintype G]

theorem PI.SerBridgeGLW.ipG_eq (hC : ConjChar) (V : FDRep ℂ G) :
    ipG V.character V.character = ∑ x, V.character x * V.character x⁻¹ := by sorry
