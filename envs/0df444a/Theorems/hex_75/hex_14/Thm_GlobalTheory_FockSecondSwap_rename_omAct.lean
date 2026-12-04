-- Prove2me | Theorems.hex_75.hex_14.Thm_GlobalTheory_FockSecondSwap_rename_omAct
-- name    : GlobalTheory.FockSecondSwap.rename_omAct
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:37:31.644724+00:00
-- url     : https://prove2.me/theorems/7514b328-3a03-5676-bb74-e0bfc63ce6d7
-- title:
--   Fock Second Swap: rename om Act
-- statement:
--   The Fock Second Swap construction uses the rename om Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasFormNegOfPairBounds.lean#L68-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasFormNegOfPairBounds.lean#L68-L81

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_1c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirFockAct1SubCasimirFockAct2
import Definitions.hex_d4.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasFormNegOfPairBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.FockSecondSwap
variable {p q r s : ℕ}

theorem GlobalTheory.FockSecondSwap.rename_omAct (Z : Matrix (Ln p q r s) (Ln p q r s) ℂ) (f : Pol p q r s) :
    rename (swapLn p q r s) (omAct p q r s Z f) = -(omAct p q s r (swapM Z) (rename (swapLn p q r s) f)) := by sorry
