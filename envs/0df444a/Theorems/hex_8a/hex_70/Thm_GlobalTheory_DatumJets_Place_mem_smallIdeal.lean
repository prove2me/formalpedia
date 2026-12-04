-- Prove2me | Theorems.hex_8a.hex_70.Thm_GlobalTheory_DatumJets_Place_mem_smallIdeal
-- name    : GlobalTheory.DatumJets.Place.mem_smallIdeal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T12:34:58.09797+00:00
-- url     : https://prove2.me/theorems/8a701938-80ef-5c9e-b085-dea878b2020a
-- title:
--   Place: mem small Ideal
-- statement:
--   The Place construction uses the mem small Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PlaceOverPInducedByAlgebraicPadicEmbedding.lean#L35-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PlaceOverPInducedByAlgebraicPadicEmbedding.lean#L35-L35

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

theorem GlobalTheory.DatumJets.Place.mem_smallIdeal (ι : K →+* ℂ_[p]) (y : 𝓞 K) : y ∈ smallIdeal ι ↔ ‖ι (y : K)‖ < 1 := by sorry
