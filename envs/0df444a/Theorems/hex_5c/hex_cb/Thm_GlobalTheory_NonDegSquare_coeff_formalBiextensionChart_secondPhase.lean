-- Prove2me | Theorems.hex_5c.hex_cb.Thm_GlobalTheory_NonDegSquare_coeff_formalBiextensionChart_secondPhase
-- name    : GlobalTheory.NonDegSquare.coeff_formalBiextensionChart_secondPhase
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:58:23.247306+00:00
-- url     : https://prove2.me/theorems/5ccb9b39-d83b-5108-bf84-8f50e9058576
-- title:
--   Non Deg Square: coeff formal Biextension Chart second Phase
-- statement:
--   The Non Deg Square construction uses the coeff formal Biextension Chart second Phase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NonDegenerateFormalBiextensionSquare.lean#L172-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NonDegenerateFormalBiextensionSquare.lean#L172-L197

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_8f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawSelfConjugateSquar
import Definitions.hex_bc.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonDegenerateFormalBiextensionSquare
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
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  (Y : FBChart C V O dd) {σ τ : Type}

theorem GlobalTheory.NonDegSquare.coeff_formalBiextensionChart_secondPhase (μ : Fin 2 × Fin dd →₀ ℕ) (i : Fin dd) :
    coeff (μ.mapDomain (fun p : Fin 2 × Fin dd => (p.1.succ, p.2)) + Finsupp.single ((0 : Fin 3), i) 1) Y.B.ph2 =
      coeff (μ.mapDomain (fun p : Fin 2 × Fin dd => (p.1.succ, p.2)) + Finsupp.single ((0 : Fin 3), i) 1)
        (dfc Y (pt C dd (0 : Fin 3)) (pt C dd 1) (pt C dd 2)) := by sorry
