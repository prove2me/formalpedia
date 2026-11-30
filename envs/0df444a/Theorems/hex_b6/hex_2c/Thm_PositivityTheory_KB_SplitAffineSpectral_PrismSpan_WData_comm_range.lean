-- Prove2me | Theorems.hex_b6.hex_2c.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_WData_comm_range
-- name    : PositivityTheory.KB.SplitAffineSpectral.PrismSpan.WData.comm_range
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:26:41.288615+00:00
-- url     : https://prove2.me/theorems/b62cd530-f93f-55a4-9f41-e5c348caee82
-- title:
--   WData: comm range
-- statement:
--   The WData construction uses the comm range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SpanInj.lean#L27-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SpanInj.lean#L27-L27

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

theorem PositivityTheory.KB.SplitAffineSpectral.PrismSpan.WData.comm_range (g : P) (_hg : g ∈ Set.range W.ι) : g * W.t = W.t * g := by sorry
