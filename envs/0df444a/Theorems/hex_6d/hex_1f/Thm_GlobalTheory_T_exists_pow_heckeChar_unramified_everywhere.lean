-- Prove2me | Theorems.hex_6d.hex_1f.Thm_GlobalTheory_T_exists_pow_heckeChar_unramified_everywhere
-- name    : GlobalTheory.T.exists_pow_heckeChar_unramified_everywhere
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:31:17.471615+00:00
-- url     : https://prove2.me/theorems/6d1f135f-f5a8-55e1-930d-07b37e709f84
-- title:
--   T: exists pow hecke Char unramified everywhere
-- statement:
--   The T construction uses the exists pow hecke Char unramified everywhere property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsPowHeckeCharUnramifiedEverywhereStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsPowHeckeCharUnramifiedEverywhereStatement.lean#L7-L8

import Mathlib
import Definitions.hex_84.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPowHeckeCharUnramifiedEverywhere
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_46.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPowHeckeCharUnramifiedEverywhereStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_pow_heckeChar_unramified_everywhere : ∀ (L : Type) [Field L] [NumberField L] (χ : Formalism.L2.Host.HChar L), ∃ N : ℕ, 0 < N ∧ ∀ v : HeightOneSpectrum (𝓞 L), (χ ^ N).UnrAt v := by sorry
