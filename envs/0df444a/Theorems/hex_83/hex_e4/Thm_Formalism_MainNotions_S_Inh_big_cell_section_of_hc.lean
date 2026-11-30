-- Prove2me | Theorems.hex_83.hex_e4.Thm_Formalism_MainNotions_S_Inh_big_cell_section_of_hc
-- name    : Formalism.MainNotions.S.Inh.big_cell_section_of_hc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:08:36.567011+00:00
-- url     : https://prove2.me/theorems/83e4cdfd-b135-5e11-beed-6cf63b2a032f
-- title:
--   Inh: big cell section of hc
-- statement:
--   The Inh construction uses the big cell section of hc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L862-L864
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L862-L864

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix MeasureTheory
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR

theorem Formalism.MainNotions.S.Inh.big_cell_section_of_hc (L : Lev) (u u' : Fin (L.k0 + 1) → ℝ) (hT : 0 < L.T) (hT' : 0 < L.T') (h : L.HC u u') :
    ∃ μsec, IsSection (L.k0 + 1) L.r L.z L.z' μsec := by sorry
