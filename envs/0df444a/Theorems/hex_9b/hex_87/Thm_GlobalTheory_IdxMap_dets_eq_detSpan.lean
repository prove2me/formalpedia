-- Prove2me | Theorems.hex_9b.hex_87.Thm_GlobalTheory_IdxMap_dets_eq_detSpan
-- name    : GlobalTheory.IdxMap.dets_eq_detSpan
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:50:23.240252+00:00
-- url     : https://prove2.me/theorems/9b8784b6-b57e-544d-8924-8709f871c4d6
-- title:
--   Idx Map: dets eq det Span
-- statement:
--   The Idx Map construction uses the dets eq det Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDeterminantIndexIdealMapInjectiveEqColon.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDeterminantIndexIdealMapInjectiveEqColon.lean#L12-L22

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_a3.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Dets
import Definitions.hex_00.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDegreeEqSublatticeDegreeAddLogIndex
import Definitions.hex_dd.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDeterminantIndexIdealMapInjectiveEqColon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory GlobalTheory.IdxMap

theorem GlobalTheory.IdxMap.dets_eq_detSpan (F : Type) [Field F] [NumberField F] (p : ℕ) (L : Submodule (𝓞 F) (Fin p → F)) :
    GlobalTheory.IdxTensor.dets F p L = GlobalTheory.BetaEx.detSpan L := by sorry
