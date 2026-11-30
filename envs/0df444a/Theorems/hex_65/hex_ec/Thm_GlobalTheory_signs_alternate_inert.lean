-- Prove2me | Theorems.hex_65.hex_ec.Thm_GlobalTheory_signs_alternate_inert
-- name    : GlobalTheory.signs_alternate_inert
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:37:16.658191+00:00
-- url     : https://prove2.me/theorems/65ec2932-035a-539b-842c-7ab7bf0a5195
-- title:
--   Global Theory: signs alternate inert
-- statement:
--   The Global Theory construction uses the signs alternate inert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EmbeddingSignAlternateOfSignNeg.lean#L9-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EmbeddingSignAlternateOfSignNeg.lean#L9-L37

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_bf.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EmbeddingSignAlternateOfSignNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory

theorem GlobalTheory.signs_alternate_inert : ∀ {fr : Formalism.HC.Frame} (ε : ℤˣ) (τ φ : fr.GG), φ.1.2 = -1 →
    Alternates (fun i : ZMod (orderOf φ) => pos ε (letter τ φ i)) ∧
      Alternates (fun i : ZMod (orderOf φ) => !pos ε (letter τ φ i)) := by sorry
