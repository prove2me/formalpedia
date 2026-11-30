-- Prove2me | Theorems.hex_a7.hex_08.Thm_P2M_GlobalTheory_SeriesFrobRoot_pderiv_map__62ad8991e97c
-- name    : P2M_GlobalTheory_SeriesFrobRoot_pderiv_map__62ad8991e97c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:21:32.563118+00:00
-- url     : https://prove2.me/theorems/a7083449-bfe2-4bc2-877b-0beb2a257e48
-- title:
--   P2 M Global Theory Series Frob Root pderiv map  62ad8991e97c: P2 M Global Theory Series Frob Root pderiv map  62ad8991e97c
-- statement:
--   The P2 M Global Theory Series Frob Root pderiv map  62ad8991e97c construction uses the P2 M Global Theory Series Frob Root pderiv map  62ad8991e97c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesLthPowerOfPderivVanishModMaximal.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesLthPowerOfPderivVanishModMaximal.lean#L60-L63

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_c6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EqZeroOfGe
import Definitions.hex_54.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesLthPowerOfPderivVanishModMaximal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.SeriesFrobRoot
variable {C : Type} [Field C] {V : VF C} {σ : Type}
open TeichPair

theorem P2M_GlobalTheory_SeriesFrobRoot_pderiv_map__62ad8991e97c {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (i : σ) (F : MvPowerSeries σ R) :
    MvPowerSeries.pderiv S i (MvPowerSeries.map φ F) = MvPowerSeries.map φ (MvPowerSeries.pderiv R i F) := by sorry

alias «GlobalTheory».«SeriesFrobRoot».«pderiv_map'» := P2M_GlobalTheory_SeriesFrobRoot_pderiv_map__62ad8991e97c
