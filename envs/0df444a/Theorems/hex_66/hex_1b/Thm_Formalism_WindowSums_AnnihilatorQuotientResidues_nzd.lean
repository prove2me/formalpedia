-- Prove2me | Theorems.hex_66.hex_1b.Thm_Formalism_WindowSums_AnnihilatorQuotientResidues_nzd
-- name    : Formalism.WindowSums.AnnihilatorQuotientResidues.nzd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:54:37.051877+00:00
-- url     : https://prove2.me/theorems/661b41f8-fdb8-53c1-a226-e92bc681b635
-- title:
--   Annihilator Quotient Residues: nzd
-- statement:
--   The Annihilator Quotient Residues construction uses the nzd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WindowSums/AnnihilatorPolynomials/FirstCoefficientBoundHolds.lean#L46-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WindowSums/AnnihilatorPolynomials/FirstCoefficientBoundHolds.lean#L46-L69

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

theorem Formalism.WindowSums.AnnihilatorQuotientResidues.nzd {ℓ : ℕ} (hℓ : Irreducible (ℓ : O)) (ε u : PowerSeries O) (hu : IsUnit u) (y : ℕ) :
    ∀ (t : ℕ) (g : PowerSeries O), PowerSeries.C (ℓ : O) ^ t ∣ p1 ℓ ε u ^ y * g →
      PowerSeries.C (ℓ : O) ^ t ∣ g := by sorry
