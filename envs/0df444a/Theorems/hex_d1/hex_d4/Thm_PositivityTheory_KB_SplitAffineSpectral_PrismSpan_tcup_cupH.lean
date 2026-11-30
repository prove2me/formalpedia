-- Prove2me | Theorems.hex_d1.hex_d4.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_tcup_cupH
-- name    : PositivityTheory.KB.SplitAffineSpectral.PrismSpan.tcup_cupH
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:10:05.562504+00:00
-- url     : https://prove2.me/theorems/d1d47c28-600c-56d9-9774-1b28f48611bb
-- title:
--   Prism Span: tcup cup H
-- statement:
--   The Prism Span construction uses the tcup cup H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SpanCup.lean#L85-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SpanCup.lean#L85-L88

import Definitions.hex_17.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanPrism
import Definitions.hex_4b.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanCup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.PrismSpan
open PositivityTheory.KB.SplitAffineSpectral
variable {P : Type} [Group P]

theorem PositivityTheory.KB.SplitAffineSpectral.PrismSpan.tcup_cupH (l : Additive P →+ ℝ) {q : ℕ} (β : Fin q → (Additive P →+ ℝ)) :
    tcup l (cupH β) = cupH (Fin.cons l β) := by sorry
