-- Prove2me | Theorems.hex_54.hex_13.Thm_GlobalTheory_CxUnfoldGen_card_stabilizer_smul_inf
-- name    : GlobalTheory.CxUnfoldGen.card_stabilizer_smul_inf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:26:51.141418+00:00
-- url     : https://prove2.me/theorems/541341c9-5bb1-5d3b-b1e2-22925cfde34a
-- title:
--   Cx Unfold Gen: card stabilizer smul inf
-- statement:
--   The Cx Unfold Gen construction uses the card stabilizer smul inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugacyClassPartEqWeightMulKottwitzPointSum.lean#L20-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugacyClassPartEqWeightMulKottwitzPointSum.lean#L20-L36

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_ae.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToVInjective
import Definitions.hex_98.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumDoubleCosetEqFinsumOrbit
import Definitions.hex_99.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixLineConjIff
import Definitions.hex_f7.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianPositivityInvariant
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugacyClassPartEqWeightMulKottwitzPointSum
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.CxUnfoldGen
open GlobalTheory.CxUnfold
variable {Γ : Type} [Group Γ]

theorem GlobalTheory.CxUnfoldGen.card_stabilizer_smul_inf {X : Type} [MulAction Γ X] (Z : Subgroup Γ) {ζ : Γ} (hζ : ζ ∈ Z) (a : X) :
    Nat.card (MulAction.stabilizer Γ (ζ • a) ⊓ Z : Subgroup Γ) = Nat.card (MulAction.stabilizer Γ a ⊓ Z : Subgroup Γ) := by sorry
