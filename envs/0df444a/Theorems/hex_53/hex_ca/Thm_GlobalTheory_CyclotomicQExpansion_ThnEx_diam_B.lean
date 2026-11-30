-- Prove2me | Theorems.hex_53.hex_ca.Thm_GlobalTheory_CyclotomicQExpansion_ThnEx_diam_B
-- name    : GlobalTheory.CyclotomicQExpansion.ThnEx.diam_B
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T17:31:08.50013+00:00
-- url     : https://prove2.me/theorems/53ca8ef2-f1cc-5b67-9e6a-f7c9c1a0d340
-- title:
--   Thn Ex: diam B
-- statement:
--   The Thn Ex construction uses the diam B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaLatticeDiamondAction.lean#L110-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaLatticeDiamondAction.lean#L110-L115

import Mathlib
import Definitions.hex_1a.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThNSpec
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Definitions.hex_f3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerIntegrality
import Definitions.hex_8f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCuspFunctionalOddWeightOddPrimeStatement
import Definitions.hex_db.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeDiamondAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open Matrix GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
noncomputable section
open GlobalTheory GlobalTheory.CyclotomicQExpansion GlobalTheory.CyclotomicQExpansion.ThnEx
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.CyclotomicQExpansion.ThnEx.diam_B (X : Tower Ω ε) (N l w d : ℕ) [Fact l.Prime] (hN : 0 < N) (hNl : Nat.Coprime N l)
    (hd : Nat.Coprime d N) (b : X.Fn l) (hb : b ∈ X.B N l w) :
    X.act l (sgD N l d : Matrix (Fin 2) (Fin 2) ℤ) b ∈ X.B N l w := by sorry
