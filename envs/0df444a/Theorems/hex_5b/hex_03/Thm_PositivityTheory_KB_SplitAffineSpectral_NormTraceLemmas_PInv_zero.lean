-- Prove2me | Theorems.hex_5b.hex_03.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_PInv_zero
-- name    : PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas.PInv.zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:16:35.365431+00:00
-- url     : https://prove2.me/theorems/5b03c52a-d1ea-5d42-a6c4-86fbaf4d74dc
-- title:
--   PInv: zero
-- statement:
--   The PInv construction uses the zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/RowExact.lean#L64-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/RowExact.lean#L64-L64

import Definitions.hex_19.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_CoreDefs
import Definitions.hex_2c.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_RowExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas
variable {P Q : Type} [Group P] [Group Q]
variable (pr : P →* Q)

theorem PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas.PInv.zero {a b : ℕ} : PInv pr (0 : Bi P Q a b) := by sorry
