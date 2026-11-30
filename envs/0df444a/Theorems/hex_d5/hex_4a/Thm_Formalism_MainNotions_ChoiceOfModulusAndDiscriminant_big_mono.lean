-- Prove2me | Theorems.hex_d5.hex_4a.Thm_Formalism_MainNotions_ChoiceOfModulusAndDiscriminant_big_mono
-- name    : Formalism.MainNotions.ChoiceOfModulusAndDiscriminant.big_mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:51:40.195901+00:00
-- url     : https://prove2.me/theorems/d54a8509-118b-52a5-8843-35f87cd8ee8c
-- title:
--   Choice Of Modulus And Discriminant: big mono
-- statement:
--   The Choice Of Modulus And Discriminant construction uses the big mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ChoiceOfModulusAndDiscriminant.lean#L95-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ChoiceOfModulusAndDiscriminant.lean#L95-L106

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory TensorProduct
open scoped ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ChoiceOfModulusAndDiscriminant
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA

theorem Formalism.MainNotions.ChoiceOfModulusAndDiscriminant.big_mono {C C' : ℝ} (h : C ≤ C') {L : Lev} {N : ℕ} {A : ℝ} {mm : ℕ} (hB : Big C' L N A mm) :
    Big C L N A mm := by sorry
