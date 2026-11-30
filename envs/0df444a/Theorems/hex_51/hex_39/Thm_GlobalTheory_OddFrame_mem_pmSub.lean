-- Prove2me | Theorems.hex_51.hex_39.Thm_GlobalTheory_OddFrame_mem_pmSub
-- name    : GlobalTheory.OddFrame.mem_pmSub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:42:56.96033+00:00
-- url     : https://prove2.me/theorems/51395954-e2d2-55d6-8240-95f0104290ed
-- title:
--   Odd Frame: mem pm Sub
-- statement:
--   The Odd Frame construction uses the mem pm Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPlusMinusCosetRepresentativesTwoMulCard.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPlusMinusCosetRepresentativesTwoMulCard.lean#L31-L32

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_a2.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlusMinusCosetRepresentativesTwoMulCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
noncomputable section
open GlobalTheory GlobalTheory.OddFrame

theorem GlobalTheory.OddFrame.mem_pmSub {Γ : Subgroup SL(2, ℤ)} {g : SL(2, ℤ)} : g ∈ pmSub Γ ↔ g ∈ Γ ∨ -g ∈ Γ := by sorry
