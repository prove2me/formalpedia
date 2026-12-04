-- Prove2me | Theorems.hex_5b.hex_8a.Thm_GlobalTheory_DatumJets_Place_valuation_le_one_of_norm
-- name    : GlobalTheory.DatumJets.Place.valuation_le_one_of_norm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T13:05:00.115152+00:00
-- url     : https://prove2.me/theorems/5b8a0aa8-4186-59cd-9d60-331138f76eea
-- title:
--   Place: valuation le one of norm
-- statement:
--   The Place construction uses the valuation le one of norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PlaceOverPInducedByAlgebraicPadicEmbedding.lean#L104-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PlaceOverPInducedByAlgebraicPadicEmbedding.lean#L104-L129

import Mathlib
import Definitions.hex_99.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypePrimeBadPrimesLevelsHypotheses
import Definitions.hex_f3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFacts
import Definitions.hex_77.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceOverPInducedByAlgebraicPadicEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H
noncomputable section
open GlobalTheory GlobalTheory.DatumJets GlobalTheory.DatumJets.Place
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.DatumJets.Place.valuation_le_one_of_norm (ι : K →+* ℂ_[p]) (w : HeightOneSpectrum (𝓞 K))
    (hw : ∀ y : 𝓞 K, y ∈ w.asIdeal ↔ ‖ι (y : K)‖ < 1) (x : K) (hx : ‖ι x‖ ≤ 1) :
    w.valuation K x ≤ 1 := by sorry
