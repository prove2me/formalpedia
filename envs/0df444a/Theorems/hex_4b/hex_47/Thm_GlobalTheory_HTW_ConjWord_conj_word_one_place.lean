-- Prove2me | Theorems.hex_4b.hex_47.Thm_GlobalTheory_HTW_ConjWord_conj_word_one_place
-- name    : GlobalTheory.HTW.ConjWord.conj_word_one_place
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:53:06.985886+00:00
-- url     : https://prove2.me/theorems/4b478643-05b3-5422-84b1-30d1feb7ea5b
-- title:
--   Conj Word: conj word one place
-- statement:
--   The Conj Word construction uses the conj word one place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ComplexConjugationOrbitOneRealPlace.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ComplexConjugationOrbitOneRealPlace.lean#L14-L21

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_cc.hex_87.Def_Development_AutomorphicArithmetic_CyclotomicBounds_PlaceOfLetterInjective
import Definitions.hex_d7.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ComplexConjugationOrbitOneRealPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW GlobalTheory.HTW.ConjWord

theorem GlobalTheory.HTW.ConjWord.conj_word_one_place {fr : Formalism.HC.Frame} (τ : fr.GG) :
    orderOf fr.cc = 2 ∧ ∀ i : ZMod (orderOf fr.cc), plc (letter τ fr.cc i) = plc τ := by sorry
