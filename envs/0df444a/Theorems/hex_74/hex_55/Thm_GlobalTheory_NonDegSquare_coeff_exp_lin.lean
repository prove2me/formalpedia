-- Prove2me | Theorems.hex_74.hex_55.Thm_GlobalTheory_NonDegSquare_coeff_exp_lin
-- name    : GlobalTheory.NonDegSquare.coeff_exp_lin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:58:23.952577+00:00
-- url     : https://prove2.me/theorems/74557dab-028b-5b81-b5e6-63e2a0127933
-- title:
--   Non Deg Square: coeff exp lin
-- statement:
--   The Non Deg Square construction uses the coeff exp lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NonDegenerateFormalBiextensionSquare.lean#L75-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NonDegenerateFormalBiextensionSquare.lean#L75-L94

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_8f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawSelfConjugateSquar
import Definitions.hex_bc.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonDegenerateFormalBiextensionSquare
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open MvPowerSeries Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.RowLawSquare ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.NonDegSquare
variable {C : Type} [Field C] {σ τ : Type} {dd : ℕ}

theorem GlobalTheory.NonDegSquare.coeff_exp_lin [CharZero C] (w : τ → ℕ) {D : MvPowerSeries τ C}
    (hD : ∀ m, Finsupp.weight w m < 1 → coeff m D = 0) {m : τ →₀ ℕ} (hm : Finsupp.weight w m = 1) :
    coeff m (PowerSeries.subst D (PowerSeries.exp C)) = coeff m D := by sorry
