-- Prove2me | Theorems.hex_85.hex_01.Thm_GlobalTheory_FockSecondSwap_trace_tJ
-- name    : GlobalTheory.FockSecondSwap.trace_tJ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:37:22.885494+00:00
-- url     : https://prove2.me/theorems/85018eb9-90fe-5417-8ab2-be8f941bd1bb
-- title:
--   Fock Second Swap: trace t J
-- statement:
--   The Fock Second Swap construction uses the trace t J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasFormNegOfPairBounds.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasFormNegOfPairBounds.lean#L30-L31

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

theorem GlobalTheory.FockSecondSwap.trace_tJ (X : Mat p q) : (tJ X).trace = X.trace := by sorry
