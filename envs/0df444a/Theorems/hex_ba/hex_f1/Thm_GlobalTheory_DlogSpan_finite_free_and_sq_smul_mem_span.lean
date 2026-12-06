-- Prove2me | Theorems.hex_ba.hex_f1.Thm_GlobalTheory_DlogSpan_finite_free_and_sq_smul_mem_span
-- name    : GlobalTheory.DlogSpan.finite_free_and_sq_smul_mem_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:51:43.002062+00:00
-- url     : https://prove2.me/theorems/baf15de3-ac6b-5e5e-9b6b-a243879c24a3
-- title:
--   Dlog Span: finite free and sq smul mem span
-- statement:
--   The Dlog Span construction uses the finite free and sq smul mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupOmegaFiniteFreeAndPSqMemDlogSpan.lean#L59-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupOmegaFiniteFreeAndPSqMemDlogSpan.lean#L59-L105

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

theorem GlobalTheory.DlogSpan.finite_free_and_sq_smul_mem_span : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O] (ε : PreTilt O p) (hε : GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.IsPrimitiveSystem ε), v.Integers O → GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.HodgeTateSandwichAt hε → ∀ G : PDivGroup p O, Module.Finite O G.omega ∧ Module.Free O G.omega ∧ ∀ w : G.omega, (p : O) ^ 2 • w ∈ Submodule.span O (Set.range (dlog (G := G))) := by sorry
