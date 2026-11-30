-- Prove2me | Theorems.hex_ba.hex_88.Thm_GlobalTheory_SmGL_RankLeOne_scalar_det_of_subsingleton
-- name    : GlobalTheory.SmGL.RankLeOne.scalar_det_of_subsingleton
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:23:52.753737+00:00
-- url     : https://prove2.me/theorems/ba887a37-62f6-5ffa-b3b8-db6291ff20be
-- title:
--   Rank Le One: scalar det of subsingleton
-- statement:
--   The Rank Le One construction uses the scalar det of subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsEquivDetCharacterOfIrreducibleRankLeOne.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsEquivDetCharacterOfIrreducibleRankLeOne.lean#L11-L17

import Mathlib
import Definitions.hex_e8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstAddCommGroupTwo
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_c8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEquivDetCharacterOfIrreducibleRankLeOne
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SmGL.Exponents ValuativeRel
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.RankLeOne

theorem GlobalTheory.SmGL.RankLeOne.scalar_det_of_subsingleton {k : Type} [CommRing k] {c : Type} [Fintype c] [DecidableEq c] [Subsingleton c]
    (g : GL c k) : Matrix.GeneralLinearGroup.scalar c (Matrix.GeneralLinearGroup.det g) = g := by sorry
