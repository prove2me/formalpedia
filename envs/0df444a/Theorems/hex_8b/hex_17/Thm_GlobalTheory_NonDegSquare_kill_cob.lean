-- Prove2me | Theorems.hex_8b.hex_17.Thm_GlobalTheory_NonDegSquare_kill_cob
-- name    : GlobalTheory.NonDegSquare.kill_cob
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:58:23.638298+00:00
-- url     : https://prove2.me/theorems/8b177c36-cf54-5a27-82d1-9a0dfb7d30c4
-- title:
--   Non Deg Square: kill cob
-- statement:
--   The Non Deg Square construction uses the kill cob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NonDegenerateFormalBiextensionSquare.lean#L260-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NonDegenerateFormalBiextensionSquare.lean#L260-L278

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_8f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawSelfConjugateSquar
import Definitions.hex_bc.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonDegenerateFormalBiextensionSquare
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj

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

theorem GlobalTheory.NonDegSquare.kill_cob (col : Fin 2) (b : MvPowerSeries (Fin 2 × Fin dd) C) :
    killCompl (emb dd fun _ => col) (cob (Y.rawSelf p) b) =
      ev (n := 2) ![addOf Y.B.G.F (pt C dd 0) (pt C dd 1)] (subst (inj col (pt C dd (0 : Fin 1))) b) -
        ev (n := 2) ![pt C dd 0] (subst (inj col (pt C dd (0 : Fin 1))) b) -
        ev (n := 2) ![pt C dd 1] (subst (inj col (pt C dd (0 : Fin 1))) b) := by sorry
