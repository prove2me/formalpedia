-- Prove2me | Theorems.hex_c5.hex_80.Thm_GlobalTheory_CartanInt_exp_mem_Kc
-- name    : GlobalTheory.CartanInt.exp_mem_Kc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:07:39.348273+00:00
-- url     : https://prove2.me/theorems/c580aa16-2d8e-5afc-abce-d129c183184d
-- title:
--   Cartan Int: exp mem Kc
-- statement:
--   The Cartan Int construction uses the exp mem Kc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MatrixEntryNormSumUpperRightBlockElementPLe.lean#L36-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MatrixEntryNormSumUpperRightBlockElementPLe.lean#L36-L54

import Mathlib
import Definitions.hex_cb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StarMulOfMemKc
import Definitions.hex_cb.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsInvInvariantOfRight
import Definitions.hex_8c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumNormEntriesLeSumSingularValuesStatement
import Definitions.hex_1b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableCoshPowStatement
import Definitions.hex_1a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralExpNegMulSumNormStatement
import Definitions.hex_75.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LamBallULeStatement
import Definitions.hex_a5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpLogNearOneStatement
import Definitions.hex_66.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHermitianLogUnitaryBlockDiagonalStatement
import Definitions.hex_5d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumNormSqExpHermSubOneLeBlockMatStatement
import Definitions.hex_9b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsometricChartBlockHermitianStatement
import Definitions.hex_68.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InvariantMeasureLowerBoundOfChartStatement
import Definitions.hex_2d.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoshConstNumericalBoundStatement
import Definitions.hex_23.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MatrixEntryNormSumUpperRightBlockElementPLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower GlobalTheory.CartanInt Matrix MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CartanInt
variable {p q : ℕ}

theorem GlobalTheory.CartanInt.exp_mem_Kc {H : Mat p q} (h : Hᴴ = H) (hK : IsKC H) :
    GlobalTheory.CompactDualExists.expU ⟨Complex.I • H, smul_mem_lieU h hK⟩ ∈ Kc p q := by sorry
