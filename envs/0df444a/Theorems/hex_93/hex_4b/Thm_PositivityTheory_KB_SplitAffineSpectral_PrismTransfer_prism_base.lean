-- Prove2me | Theorems.hex_93.hex_4b.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismTransfer_prism_base
-- name    : PositivityTheory.KB.SplitAffineSpectral.PrismTransfer.prism_base
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:59:50.112227+00:00
-- url     : https://prove2.me/theorems/934b78fe-51bc-5007-8395-1584b4668da6
-- title:
--   Prism Transfer: prism base
-- statement:
--   The Prism Transfer construction uses the prism base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/TransferPrism.lean#L68-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/TransferPrism.lean#L68-L76

import Mathlib
import Definitions.hex_7a.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_Transfer
import Definitions.hex_66.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_TransferPrism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.PrismTransfer
open PositivityTheory.KB.SplitAffineSpectral
variable {Y : Type}

theorem PositivityTheory.KB.SplitAffineSpectral.PrismTransfer.prism_base (φ : Y → Y) (F : (Fin 2 → Y) → ℝ) (x : Fin 2 → Y) :
    dc (prism φ 0 F) x + prism φ 1 (dc F) x = F (φ ∘ x) - F x := by sorry
