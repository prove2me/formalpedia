-- Prove2me | Theorems.hex_ad.hex_87.Thm_UpperTheory_Esk_Fin0Aux_count_rep
-- name    : UpperTheory.Esk.Fin0Aux.count_rep
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:05:53.079845+00:00
-- url     : https://prove2.me/theorems/ad871558-63f5-476d-8ca4-63571a1d8e1b
-- title:
--   Fin0 Aux: count rep
-- statement:
--   The Fin0 Aux construction uses the count rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/FiniteSystemProof.lean#L94-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/FiniteSystemProof.lean#L94-L98

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_1b.hex_5a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_FiniteSystemProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.Fin0Aux

theorem UpperTheory.Esk.Fin0Aux.count_rep {J : Type} [DecidableEq J] (l : List J) (j : J) (n : ℕ) :
    ((List.replicate n l).flatten).count j = n * l.count j := by sorry
