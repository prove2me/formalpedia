-- Prove2me | Theorems.hex_b7.hex_34.Thm_Formalism_MainNotions_S_Inh_standard_datum_of_level_data
-- name    : Formalism.MainNotions.S.Inh.standard_datum_of_level_data
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:09:33.371209+00:00
-- url     : https://prove2.me/theorems/b7345d90-5e7c-5a54-b014-7f77fc98aff4
-- title:
--   Inh: standard datum of level data
-- statement:
--   The Inh construction uses the standard datum of level data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L654-L658
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L654-L658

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

theorem Formalism.MainNotions.S.Inh.standard_datum_of_level_data (D : Formalism.BasicNotions.D7) {k0 : ℕ} (hk : k0 + 1 = D.R.k) (L : LocBessel (k0 + 1) D.R.rS) (I : Set ℝ)
    (hε : ∀ i, L.ε i = epsSH D.R (Fin.cast (by rw [hk]) i)) (hc : L.c = cStd)
    (hz : L.z = negativeBasisVector k0 D.R.rS) (hz' : L.z' = negativeBasisVector k0 D.R.rS) (hI : Formalism.MainNotions.S.IsCutS L.u L.u' I)
    (hρ : ∃ ρ : Fin k0 → ℝ, Interlace L.u ρ ∧ Interlace L.u' ρ) : UnitaryLevelOperators.Std D hk L (bigCellSectionMatrix k0) I := by sorry
