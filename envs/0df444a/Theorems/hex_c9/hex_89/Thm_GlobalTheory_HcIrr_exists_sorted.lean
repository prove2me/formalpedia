-- Prove2me | Theorems.hex_c9.hex_89.Thm_GlobalTheory_HcIrr_exists_sorted
-- name    : GlobalTheory.HcIrr.exists_sorted
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:00:07.902008+00:00
-- url     : https://prove2.me/theorems/c98956d3-61d4-54df-8bfb-6d9435bb2fa2
-- title:
--   Hc Irr: exists sorted
-- statement:
--   The Hc Irr construction uses the exists sorted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIrrRepHarishChandraDistinctCuspidalLabels.lean#L64-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIrrRepHarishChandraDistinctCuspidalLabels.lean#L64-L132

import Mathlib
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalProductMultiplicity
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrParIffCuspidalProduct
import Definitions.hex_2b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalOfIrr
import Definitions.hex_c1.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasLabelTransportEquiv
import Definitions.hex_ef.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTensorBlockExt
import Definitions.hex_75.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviPiTensorRepresentationIsIrreducibleStatement
import Definitions.hex_8e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalPiTensorNoBlockUnipotentFixedStatement
import Definitions.hex_1b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCuspidalFactorAtBlockLeviPiTensorStatement
import Definitions.hex_b8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIrrRepHarishChandraDistinctCuspidalLabels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HcIrr
open Formalism.IrreducibleCountingLemmas.TYPES Formalism.L2.DIV Polynomial CategoryTheory
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {r s : ℕ}

theorem GlobalTheory.HcIrr.exists_sorted {C : LabelConv K} (O : LabelMap K C) (b : Fin r → Fin s)
    (lam : ∀ c : Fin s, FDRep ℂ (GL {i // b i = c} K)) (hb : Function.Surjective b)
    (hl : ∀ c, Simple (lam c) ∧ IsCuspidal K (lam c)) :
    ∃ (b' : Fin r → Fin s) (lam' : ∀ c : Fin s, FDRep ℂ (GL {i // b' i = c} K)), Function.Surjective b' ∧
      Monotone b' ∧ (∀ c, Simple (lam' c) ∧ IsCuspidal K (lam' c)) ∧ (∀ c, labO O (lam' c) = labO O (lam c)) ∧
      (IsIrrRep (hcRep K b' lam') → IsIrrRep (hcRep K b lam)) := by sorry
