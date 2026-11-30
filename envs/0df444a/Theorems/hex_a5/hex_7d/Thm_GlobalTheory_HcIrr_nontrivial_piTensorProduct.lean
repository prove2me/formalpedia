-- Prove2me | Theorems.hex_a5.hex_7d.Thm_GlobalTheory_HcIrr_nontrivial_piTensorProduct
-- name    : GlobalTheory.HcIrr.nontrivial_piTensorProduct
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:59:17.00135+00:00
-- url     : https://prove2.me/theorems/a57d1e99-7be0-5ebc-bbbe-063dec572479
-- title:
--   Hc Irr: nontrivial pi Tensor Product
-- statement:
--   The Hc Irr construction uses the nontrivial pi Tensor Product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviPiTensorRepresentationIsIrreducible.lean#L105-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviPiTensorRepresentationIsIrreducible.lean#L105-L108

import Mathlib
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
import Definitions.hex_ef.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTensorBlockExt
import Definitions.hex_48.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SpanRangeEqTopOfIsIrreducible
import Definitions.hex_44.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleOuterTprod
import Definitions.hex_e1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentsSimpleFDRepFiniteFinsumEqOne
import Definitions.hex_ec.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviPiTensorRepresentationIsIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Polynomial Formalism.IrreducibleCountingLemmas.TYPES Formalism.L2.DIV GlobalTheory.HcIrr
open GlobalTheory GlobalTheory.HcIrr
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, AddCommGroup (V i)]
  [∀ i, Module ℂ (V i)]

theorem GlobalTheory.HcIrr.nontrivial_piTensorProduct [∀ i, FiniteDimensional ℂ (V i)] [∀ i, Nontrivial (V i)] :
    Nontrivial (PiTensorProduct ℂ V) := by sorry
