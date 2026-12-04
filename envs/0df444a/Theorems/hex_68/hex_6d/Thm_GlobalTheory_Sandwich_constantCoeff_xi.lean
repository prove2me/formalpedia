-- Prove2me | Theorems.hex_68.hex_6d.Thm_GlobalTheory_Sandwich_constantCoeff_xi
-- name    : GlobalTheory.Sandwich.constantCoeff_xi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:22.874801+00:00
-- url     : https://prove2.me/theorems/686dcaef-4388-5fb6-8db4-2ad8fa86a29a
-- title:
--   Sandwich: constant Coeff xi
-- statement:
--   The Sandwich construction uses the constant Coeff xi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffXiEqRootSubOnePow.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffXiEqRootSubOnePow.lean#L22-L28

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_d2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffXiEqRootSubOnePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ideal WittVector Polynomial
open GlobalTheory GlobalTheory.Sandwich

theorem GlobalTheory.Sandwich.constantCoeff_xi : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O] (ε : PreTilt O p),
    WittVector.constantCoeff (GlobalTheory.Sandwich.xi ε) = (GlobalTheory.Sandwich.root ε - 1) ^ (p - 1) := by sorry
