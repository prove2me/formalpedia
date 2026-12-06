-- Prove2me | Theorems.hex_8f.hex_8f.Thm_GlobalTheory_DlogSpan_pDivGroupOmegaBidual_dlog_eq_dual_hodgeTate
-- name    : GlobalTheory.DlogSpan.pDivGroupOmegaBidual_dlog_eq_dual_hodgeTate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:51:30.137734+00:00
-- url     : https://prove2.me/theorems/8f8f15c4-7cb3-5430-a18e-77517977b419
-- title:
--   Dlog Span: p Div Group Omega Bidual dlog eq dual hodge Tate
-- statement:
--   The Dlog Span construction uses the p Div Group Omega Bidual dlog eq dual hodge Tate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupOmegaFiniteFreeAndPSqMemDlogSpan.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupOmegaFiniteFreeAndPSqMemDlogSpan.lean#L54-L57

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
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O]

theorem GlobalTheory.DlogSpan.pDivGroupOmegaBidual_dlog_eq_dual_hodgeTate (G : PDivGroup p O) (χ : G.dual.Tate) :
    pDivGroupOmegaBidualEquiv G (dlog G χ) = hodgeTate G.dual χ := by sorry
