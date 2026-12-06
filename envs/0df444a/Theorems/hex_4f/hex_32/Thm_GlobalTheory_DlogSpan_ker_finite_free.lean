-- Prove2me | Theorems.hex_4f.hex_32.Thm_GlobalTheory_DlogSpan_ker_finite_free
-- name    : GlobalTheory.DlogSpan.ker_finite_free
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:51:37.223675+00:00
-- url     : https://prove2.me/theorems/4f32d8da-0a96-5e88-8cfd-287567db43b7
-- title:
--   Dlog Span: ker finite free
-- statement:
--   The Dlog Span construction uses the ker finite free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupOmegaFiniteFreeAndPSqMemDlogSpan.lean#L13-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupOmegaFiniteFreeAndPSqMemDlogSpan.lean#L13-L37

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

theorem GlobalTheory.DlogSpan.ker_finite_free {O : Type} [CommRing O] [IsDomain O] [ValuationRing O] {h : ℕ}
    (b : (Fin h → O) →ₗ[O] (Fin h → O)) :
    Module.Finite O (LinearMap.ker b) ∧ Module.Free O (LinearMap.ker b) := by sorry
