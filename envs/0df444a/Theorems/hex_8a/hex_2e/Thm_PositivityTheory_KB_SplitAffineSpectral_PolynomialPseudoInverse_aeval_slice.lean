-- Prove2me | Theorems.hex_8a.hex_2e.Thm_PositivityTheory_KB_SplitAffineSpectral_PolynomialPseudoInverse_aeval_slice
-- name    : PositivityTheory.KB.SplitAffineSpectral.PolynomialPseudoInverse.aeval_slice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:26:51.326068+00:00
-- url     : https://prove2.me/theorems/8a2eab71-b781-4a08-9fc2-06d128c73a06
-- title:
--   Polynomial Pseudo Inverse: aeval slice
-- statement:
--   The Polynomial Pseudo Inverse construction uses the aeval slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/AevalSlice.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/AevalSlice.lean#L20-L27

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

theorem PositivityTheory.KB.SplitAffineSpectral.PolynomialPseudoInverse.aeval_slice (t : P) {a b : ℕ} (f : Polynomial ℝ) (x : Bi P Q a b) (x' : Fin a → Q) :
    (Polynomial.aeval (TcL t a b) f x) x' = Polynomial.aeval (mapOp (fun y => t⁻¹ * y * t) b) f (x x') := by sorry
