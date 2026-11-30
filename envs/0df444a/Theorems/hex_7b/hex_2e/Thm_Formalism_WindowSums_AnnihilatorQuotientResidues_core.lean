-- Prove2me | Theorems.hex_7b.hex_2e.Thm_Formalism_WindowSums_AnnihilatorQuotientResidues_core
-- name    : Formalism.WindowSums.AnnihilatorQuotientResidues.core
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:45:47.692153+00:00
-- url     : https://prove2.me/theorems/7b2e0294-ddf1-4976-be16-c53e784288b6
-- title:
--   Annihilator Quotient Residues: core
-- statement:
--   The Annihilator Quotient Residues construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WindowSums/AnnihilatorPolynomials/FirstCoefficientBoundHolds.lean#L71-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WindowSums/AnnihilatorPolynomials/FirstCoefficientBoundHolds.lean#L71-L127

import Definitions.hex_a9.hex_fc.Def_Formalism_WindowSums_Statement
import Definitions.hex_8c.hex_16.Def_Formalism_WindowSums_AnnihilatorPolynomials_FirstCoefficientBoundHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.WindowSums
open PowerSeries
open Formalism.WindowSums.AnnihilatorQuotientResidues
variable {O : Type} [CommRing O]
variable [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.WindowSums.AnnihilatorQuotientResidues.core {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : Irreducible (ℓ : O)) (ε u : PowerSeries O) (hu : IsUnit u)
    (y r N μ : ℕ) (hr : r < ℓ) (hN : N ≤ y) (m : ℕ → ℕ) (w : ℕ → PowerSeries O)
    (j0 : ℕ) (hj0 : j0 < N) (hw0 : IsUnit (w j0)) (hm0 : m j0 = μ)
    (hmge : ∀ j < N, μ ≤ m j) (hlt : ∀ j < j0, μ < m j) :
    (∑ j ∈ Finset.range N, PowerSeries.C (ℓ : O) ^ m j * w j * PowerSeries.X ^ r * p1 ℓ ε u ^ j) ∉
      Ideal.span {p1 ℓ ε u ^ y, PowerSeries.C (ℓ : O) ^ (μ + 1)} := by sorry
