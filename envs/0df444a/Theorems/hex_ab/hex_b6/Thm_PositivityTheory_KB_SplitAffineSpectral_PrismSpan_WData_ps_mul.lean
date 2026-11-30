-- Prove2me | Theorems.hex_ab.hex_b6.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_WData_ps_mul
-- name    : PositivityTheory.KB.SplitAffineSpectral.PrismSpan.WData.ps_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:26:42.103453+00:00
-- url     : https://prove2.me/theorems/abb659c0-33b3-5cde-bc1e-029b9053714f
-- title:
--   WData: ps mul
-- statement:
--   The WData construction uses the ps mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SpanInj.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SpanInj.lean#L33-L39

import Definitions.hex_40.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanLevel
import Definitions.hex_e2.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanInj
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
variable {G P : Type} [Group G] [Group P] (W : WData G P)

theorem PositivityTheory.KB.SplitAffineSpectral.PrismSpan.WData.ps_mul (g : P) (hg : g ∈ Set.range W.ι) (z : P) : W.ps (g * z) = g * W.ps z := by sorry
