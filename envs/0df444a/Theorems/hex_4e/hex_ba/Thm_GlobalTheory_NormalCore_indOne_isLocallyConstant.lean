-- Prove2me | Theorems.hex_4e.hex_ba.Thm_GlobalTheory_NormalCore_indOne_isLocallyConstant
-- name    : GlobalTheory.NormalCore.indOne_isLocallyConstant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:54:01.902858+00:00
-- url     : https://prove2.me/theorems/4eba542e-5fa6-5816-a894-077a5948d278
-- title:
--   Normal Core: ind One is Locally Constant
-- statement:
--   The Normal Core construction uses the ind One is Locally Constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalValueFirstClopenPartition.lean#L7-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalValueFirstClopenPartition.lean#L7-L15

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_07.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalValueFirstClopenPartition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
open GlobalTheory GlobalTheory.NormalCore

theorem GlobalTheory.NormalCore.indOne_isLocallyConstant {Z : Type} [TopologicalSpace Z] {W : Set Z} (hW : IsClopen W) :
    IsLocallyConstant (W.indicator (1 : Z → ℂ)) := by sorry
