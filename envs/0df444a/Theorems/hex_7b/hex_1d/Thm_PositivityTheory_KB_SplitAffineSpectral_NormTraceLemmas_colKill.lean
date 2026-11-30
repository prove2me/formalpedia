-- Prove2me | Theorems.hex_7b.hex_1d.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_colKill
-- name    : PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas.colKill
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:34:51.259071+00:00
-- url     : https://prove2.me/theorems/7b1df9c6-9728-598c-8fe1-a1a73ade8243
-- title:
--   Norm Trace Lemmas: col Kill
-- statement:
--   The Norm Trace Lemmas construction uses the col Kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/AevalSlice.lean#L78-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/AevalSlice.lean#L78-L121

import Definitions.hex_2c.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_RowExact
import Definitions.hex_4f.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_CoreSteps
import Definitions.hex_3c.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_AevalSlice
import Theorems.hex_a3.hex_f7.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_PInv_dv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas
open PolynomialPseudoInverse
variable {P Q : Type} [Group P] [Group Q]

theorem PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas.colKill (pr : P →* Q) (s : Q →* P) (hs : ∀ g, pr (s g) = g) (u : Q) (hu : ∀ g, g * u = u * g)
    (q : ℕ) (f : Polynomial ℝ)
    (hf : ∀ c : (Fin (q + 2) → P) → ℝ, InvS (pr.ker : Set P) c → dc c = 0 →
      ∃ e : (Fin (q + 1) → P) → ℝ, InvS (pr.ker : Set P) e ∧
        Polynomial.aeval (mapOp (fun y => (s u)⁻¹ * y * s u) (q + 2)) f c = dc e)
    {a : ℕ} (x : Bi P Q (a + 1) (q + 2)) (hx : PInv pr x) (hv : dv x = 0) :
    ∃ E : Bi P Q (a + 1) (q + 1), PInv pr E ∧ Polynomial.aeval (TcL (s u) (a + 1) (q + 2)) f x = dv E := by sorry
