-- Prove2me | Theorems.hex_80.hex_cf.Thm_GlobalTheory_HTW_conjWord_hypAT
-- name    : GlobalTheory.HTW.conjWord_hypAT
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:54:59.446489+00:00
-- url     : https://prove2.me/theorems/80cf6fcb-f023-51c8-ac9f-210d78447db3
-- title:
--   HTW: conj Word hyp AT
-- statement:
--   The HTW construction uses the conj Word hyp AT property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualOrbitPageWordConjHypATAllThick.lean#L38-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualOrbitPageWordConjHypATAllThick.lean#L38-L72

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_7e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ComplexConjugationOrbitOneRealPlaceStatement
import Definitions.hex_30.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlternatingWordLargeSizeNumericalBoundsStatement
import Definitions.hex_71.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EmbeddingSignAlternateOfSignNegStatement
import Definitions.hex_25.hex_39.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualOrbitPageWordThickIffThickEmbeddingStatement
import Definitions.hex_f3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualOrbitPageWordConjHypATAllThick
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW

theorem GlobalTheory.HTW.conjWord_hypAT {D : D7} (L : SizeData₂ D) (C : ℝ) (j : Fin D.R.m) (ε : ℤˣ) (τ : D.R.GG) (l : ℕ)
    (hR : Roomy L C) (hl : 11 ≤ l) (hτ : Thick D.host τ) :
    (pageWord L j ε τ (D.R.cc)).HypAT l ∧ ∀ i, (pageWord L j ε τ (D.R.cc)).thick i := by sorry
