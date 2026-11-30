-- Prove2me | Theorems.hex_ce.hex_f0.Thm_Formalism_WindowSums_AnnihilatorQuotientResidues_C_ne_zero
-- name    : Formalism.WindowSums.AnnihilatorQuotientResidues.C_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:54:34.904316+00:00
-- url     : https://prove2.me/theorems/cef0e5b0-be5f-45fa-ab2d-4c8fe8ac909e
-- title:
--   Annihilator Quotient Residues: C ne zero
-- statement:
--   The Annihilator Quotient Residues construction uses the C ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WindowSums/AnnihilatorPolynomials/FirstCoefficientBoundHolds.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WindowSums/AnnihilatorPolynomials/FirstCoefficientBoundHolds.lean#L41-L44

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

theorem Formalism.WindowSums.AnnihilatorQuotientResidues.C_ne_zero {ℓ : ℕ} (hℓ : Irreducible (ℓ : O)) : (PowerSeries.C (ℓ : O)) ≠ 0 := by sorry
