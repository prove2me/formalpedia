-- Prove2me | Theorems.hex_cf.hex_e2.Thm_GlobalTheory_LeviBlockFrame_blockIndex_val
-- name    : GlobalTheory.LeviBlockFrame.blockIndex_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:04:26.555538+00:00
-- url     : https://prove2.me/theorems/cfe295e3-498d-52a9-b84a-38c2eb475d77
-- title:
--   Levi Block Frame: block Index val
-- statement:
--   The Levi Block Frame construction uses the block Index val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalEntriesUpper.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalEntriesUpper.lean#L12-L18

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_55.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFieldNormValuation
import Definitions.hex_2e.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalEntriesUpper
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
open GlobalTheory GlobalTheory.LeviBlockFrame

theorem GlobalTheory.LeviBlockFrame.blockIndex_val {n i : ℕ} (hi : i + 1 ≤ n) (a : Fin (i + 2)) (k : Fin (blockSizes₂ n i a)) :
    ((blockIndex hi ⟨a, k⟩ : Fin n) : ℕ) = a + k := by sorry
