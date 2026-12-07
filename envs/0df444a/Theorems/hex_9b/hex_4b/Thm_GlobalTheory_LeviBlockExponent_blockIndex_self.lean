-- Prove2me | Theorems.hex_9b.hex_4b.Thm_GlobalTheory_LeviBlockExponent_blockIndex_self
-- name    : GlobalTheory.LeviBlockExponent.blockIndex_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:00:24.15667+00:00
-- url     : https://prove2.me/theorems/9b4b6fc2-8761-58c4-86a0-bb60900f5f9f
-- title:
--   Levi Block Exponent: block Index self
-- statement:
--   The Levi Block Exponent construction uses the block Index self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbBlockDiagonal.lean#L12-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbBlockDiagonal.lean#L12-L25

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_55.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFieldNormValuation
import Definitions.hex_be.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbBlockDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
open Matrix
open GlobalTheory GlobalTheory.LeviBlockExponent

theorem GlobalTheory.LeviBlockExponent.blockIndex_self {n i : ℕ} (hi : i + 1 ≤ n) (x : Fin (blockSizes₂ n i ⟨i, by omega⟩)) :
    blockIndex hi ⟨⟨i, by omega⟩, x⟩ = (⟨i, by omega⟩ : Fin n) := by sorry
