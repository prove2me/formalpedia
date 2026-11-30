-- Prove2me | Theorems.hex_6d.hex_93.Thm_GlobalTheory_T_twistedDualOrbitPageWord_conj_hypAT_allThick
-- name    : GlobalTheory.T.twistedDualOrbitPageWord_conj_hypAT_allThick
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:54:47.176278+00:00
-- url     : https://prove2.me/theorems/6d93f886-00aa-561c-86a8-1174104a9875
-- title:
--   T: twisted Dual Orbit Page Word conj hyp AT all Thick
-- statement:
--   The T construction uses the twisted Dual Orbit Page Word conj hyp AT all Thick property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualOrbitPageWordConjHypATAllThickStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualOrbitPageWordConjHypATAllThickStatement.lean#L8-L9

import Mathlib
import Definitions.hex_f3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualOrbitPageWordConjHypATAllThick
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_24.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualOrbitPageWordConjHypATAllThickStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.twistedDualOrbitPageWord_conj_hypAT_allThick : ∀ {D : D7} (L : SizeData₂ D) (C : ℝ) (j : Fin D.R.m) (ε : ℤˣ) (τ : D.R.GG) (l : ℕ), Roomy L C → 11 ≤ l → Thick D.host τ → (pageWord L j ε τ (D.R.cc)).HypAT l ∧ ∀ i, (pageWord L j ε τ (D.R.cc)).thick i := by sorry
