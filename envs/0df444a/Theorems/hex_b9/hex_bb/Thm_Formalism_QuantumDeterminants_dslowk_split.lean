-- Prove2me | Theorems.hex_b9.hex_bb.Thm_Formalism_QuantumDeterminants_dslowk_split
-- name    : Formalism.QuantumDeterminants.dslowk_split
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T10:18:39.51085+00:00
-- url     : https://prove2.me/theorems/b9bbb8b7-d447-4d32-8113-d734ee43cee0
-- title:
--   Quantum Determinants: dslowk split
-- statement:
--   The Quantum Determinants construction uses the dslowk split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FormalDegreeBessel/FormalDegreeRatio/DSLowK.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FormalDegreeBessel/FormalDegreeRatio/DSLowK.lean#L12-L21

import Definitions.hex_62.hex_f4.Def_Formalism_FormalDegreeBessel_StatementDS
import Definitions.hex_8e.hex_36.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_HalfSumRootsStandard
import Definitions.hex_36.hex_a3.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_DSLowK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.QuantumDeterminants
open Formalism.REAL

theorem Formalism.QuantumDeterminants.dslowk_split {α : Type*} (s : Finset α) (p q : α → Prop) [DecidablePred p] [DecidablePred q] :
    (s.filter p).card =
      (s.filter fun x => p x ∧ q x).card + (s.filter fun x => p x ∧ ¬ q x).card := by sorry
