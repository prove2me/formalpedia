-- Prove2me | Theorems.hex_71.hex_76.Thm_GlobalTheory_DlogSpan_sub_one_dvd
-- name    : GlobalTheory.DlogSpan.sub_one_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:51:37.873392+00:00
-- url     : https://prove2.me/theorems/71761137-a7c2-56b3-910d-19aaf780f237
-- title:
--   Dlog Span: sub one dvd
-- statement:
--   The Dlog Span construction uses the sub one dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupOmegaFiniteFreeAndPSqMemDlogSpan.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupOmegaFiniteFreeAndPSqMemDlogSpan.lean#L39-L45

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_c0.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupOmegaFiniteFreeAndPSqMemDlogSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta CategoryTheory
open GlobalTheory GlobalTheory.DlogSpan

theorem GlobalTheory.DlogSpan.sub_one_dvd {O : Type} [CommRing O] [IsDomain O] {ζ : O} {k : ℕ}
    (hζ : IsPrimitiveRoot ζ k) (hk : 1 < k) : ζ - 1 ∣ (k : O) := by sorry
