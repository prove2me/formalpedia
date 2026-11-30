-- Prove2me | Theorems.hex_d8.hex_46.Thm_Formalism_WindowSums_AnnihilatorQuotientResidues_map_mk_eq_zero_iff
-- name    : Formalism.WindowSums.AnnihilatorQuotientResidues.map_mk_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:54:51.226714+00:00
-- url     : https://prove2.me/theorems/d84684d1-1377-40cd-8594-0c7764a0aaf8
-- title:
--   Annihilator Quotient Residues: map mk eq zero iff
-- statement:
--   The Annihilator Quotient Residues construction uses the map mk eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WindowSums/AnnihilatorPolynomials/FirstCoefficientBoundHolds.lean#L13-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WindowSums/AnnihilatorPolynomials/FirstCoefficientBoundHolds.lean#L13-L28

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

theorem Formalism.WindowSums.AnnihilatorQuotientResidues.map_mk_eq_zero_iff (ϖ : O) (f : PowerSeries O) :
    PowerSeries.map (Ideal.Quotient.mk (Ideal.span {ϖ})) f = 0 ↔ PowerSeries.C ϖ ∣ f := by sorry
