-- Prove2me | Theorems.hex_cf.hex_a9.Thm_Formalism_WindowSums_AnnihilatorQuotientResidues_residue_map_p1_eq
-- name    : Formalism.WindowSums.AnnihilatorQuotientResidues.residue_map_p1_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:54:33.437197+00:00
-- url     : https://prove2.me/theorems/cfa94fb9-d996-456f-910d-bc600a564ab4
-- title:
--   Annihilator Quotient Residues: residue map p1 eq
-- statement:
--   The Annihilator Quotient Residues construction uses the residue map p1 eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WindowSums/AnnihilatorPolynomials/FirstCoefficientBoundHolds.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WindowSums/AnnihilatorPolynomials/FirstCoefficientBoundHolds.lean#L33-L37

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

theorem Formalism.WindowSums.AnnihilatorQuotientResidues.residue_map_p1_eq (ℓ : ℕ) (ε u : PowerSeries O) :
    PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(ℓ : O)})) (p1 ℓ ε u) =
      PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(ℓ : O)})) u * PowerSeries.X ^ ℓ := by sorry
