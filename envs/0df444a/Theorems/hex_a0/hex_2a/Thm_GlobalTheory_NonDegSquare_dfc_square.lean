-- Prove2me | Theorems.hex_a0.hex_2a.Thm_GlobalTheory_NonDegSquare_dfc_square
-- name    : GlobalTheory.NonDegSquare.dfc_square
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:58:19.938899+00:00
-- url     : https://prove2.me/theorems/a02a708b-2959-5365-8479-addabef0608a
-- title:
--   Non Deg Square: dfc square
-- statement:
--   The Non Deg Square construction uses the dfc square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NonDegenerateFormalBiextensionSquare.lean#L201-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NonDegenerateFormalBiextensionSquare.lean#L201-L206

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
variable {d : ℕ} {I0 : Type} [Fintype I0] (p : SelfData Y d I0)

theorem GlobalTheory.NonDegSquare.dfc_square {a b c : Fin 2 × Fin dd → MvPowerSeries τ C} (ha : Zc a) (hb : Zc b) (hc : Zc c) :
    hAt (Y.rawSelf p) a b + hAt (Y.rawSelf p) a c - hAt (Y.rawSelf p) a (addP (Y.rawSelf p) b c) =
      ∑ k, dfc Y (colOf a k) (colOf b k) (colOf c k) := by sorry
