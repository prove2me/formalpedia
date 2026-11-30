-- Prove2me | Theorems.hex_b9.hex_7c.Thm_GlobalTheory_HcIrr_Factor_monoEquivOfFin_blockNum
-- name    : GlobalTheory.HcIrr.Factor.monoEquivOfFin_blockNum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:59:29.773788+00:00
-- url     : https://prove2.me/theorems/b97c3582-e417-5734-8cdd-ab329039d274
-- title:
--   Factor: mono Equiv Of Fin block Num
-- statement:
--   The Factor construction uses the mono Equiv Of Fin block Num property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasCuspidalFactorAtBlockLeviPiTensor.lean#L55-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasCuspidalFactorAtBlockLeviPiTensor.lean#L55-L58

import Mathlib
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
import Definitions.hex_ef.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTensorBlockExt
import Definitions.hex_e1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentsSimpleFDRepFiniteFinsumEqOne
import Definitions.hex_74.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCuspidalFactorAtBlockLeviPiTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HcIrr GlobalTheory.HcIrr.Factor
open CategoryTheory Polynomial Formalism.IrreducibleCountingLemmas.TYPES Formalism.L2.DIV GlobalTheory.HcIrr Representation
open GlobalTheory.IndefiniteRowSideFullHecke.BlockEmbeddingFactors
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {r s : ℕ}

theorem GlobalTheory.HcIrr.Factor.monoEquivOfFin_blockNum (b : Fin r → Fin s) (c : Fin s) {d : ℕ}
    (h : Fintype.card (Block (natBlocks b) (c : ℕ)) = d) (x : {i // b i = c}) :
    ((monoEquivOfFin (Block (natBlocks b) (c : ℕ)) h (blockNum b c h x) : Block (natBlocks b) (c : ℕ)) : Fin r) = x.1 := by sorry
