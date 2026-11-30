-- Prove2me | Theorems.hex_a8.hex_9e.Thm_GlobalTheory_SplitCount_locDeg_mul_ncard
-- name    : GlobalTheory.SplitCount.locDeg_mul_ncard
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:07:26.220762+00:00
-- url     : https://prove2.me/theorems/a89ed15a-b890-5a09-a530-8abd6c6ce221
-- title:
--   Split Count: loc Deg mul ncard
-- statement:
--   The Split Count construction uses the loc Deg mul ncard property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CmHalfTypePlacesMeetConjugatePairsAndCount.lean#L13-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CmHalfTypePlacesMeetConjugatePairsAndCount.lean#L13-L42

import Mathlib
import Definitions.hex_f2.hex_c2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SplitPlaceTypes
import Definitions.hex_ab.hex_cf.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_SplitRowIffOfIsEmpty
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_f6.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPrimePlaceCmTypeConjugateStatement
import Definitions.hex_b0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CmHalfTypePlacesMeetConjugatePairsAndCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.FrobeniusOrbits GlobalTheory.IndefiniteRowSideFullHecke.SplitPlaceTypes
open GlobalTheory GlobalTheory.SplitCount

theorem GlobalTheory.SplitCount.locDeg_mul_ncard (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] {l : ℕ} (hl : l.Prime) :
    (placesOver E l).Finite ∧
      ∀ w ∈ placesOver E l, locDeg E w * (placesOver E l).ncard = Module.finrank ℚ E := by sorry
