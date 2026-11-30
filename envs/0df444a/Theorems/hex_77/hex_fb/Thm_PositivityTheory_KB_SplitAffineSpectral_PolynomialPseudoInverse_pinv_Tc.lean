-- Prove2me | Theorems.hex_77.hex_fb.Thm_PositivityTheory_KB_SplitAffineSpectral_PolynomialPseudoInverse_pinv_Tc
-- name    : PositivityTheory.KB.SplitAffineSpectral.PolynomialPseudoInverse.pinv_Tc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:26:41.350977+00:00
-- url     : https://prove2.me/theorems/77fb9555-7a5f-5263-8930-047bd73a5d72
-- title:
--   Polynomial Pseudo Inverse: pinv Tc
-- statement:
--   The Polynomial Pseudo Inverse construction uses the pinv Tc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/AevalSlice.lean#L29-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/AevalSlice.lean#L29-L40

import Definitions.hex_2c.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_RowExact
import Definitions.hex_4f.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_CoreSteps
import Definitions.hex_3c.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_AevalSlice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.PolynomialPseudoInverse
open NormTraceLemmas
variable {P Q : Type} [Group P] [Group Q]

theorem PositivityTheory.KB.SplitAffineSpectral.PolynomialPseudoInverse.pinv_Tc (pr : P →* Q) (s : Q →* P) (hs : ∀ g, pr (s g) = g) (u : Q) (hu : ∀ g, g * u = u * g)
    {a b : ℕ} {F : Bi P Q a b} (hF : PInv pr F) : PInv pr (Tc (s u) F) := by sorry
