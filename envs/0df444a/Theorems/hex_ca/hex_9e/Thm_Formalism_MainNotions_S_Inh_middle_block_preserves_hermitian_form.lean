-- Prove2me | Theorems.hex_ca.hex_9e.Thm_Formalism_MainNotions_S_Inh_middle_block_preserves_hermitian_form
-- name    : Formalism.MainNotions.S.Inh.middle_block_preserves_hermitian_form
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:37:37.096883+00:00
-- url     : https://prove2.me/theorems/ca9e1382-54cf-5dc1-8c5c-3fda9f9c841c
-- title:
--   Inh: middle block preserves hermitian form
-- statement:
--   The Inh construction uses the middle block preserves hermitian form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L1045-L1058
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L1045-L1058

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
variable (k r : ℕ)
variable {k r}

theorem Formalism.MainNotions.S.Inh.middle_block_preserves_hermitian_form (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (hU : g ∈ UH (Hpk k r))
    (hfix : ∀ a : Fin r, g *ᵥ bvec (eI k r a) = bvec (eI k r a) ∧ g *ᵥ bvec (esI k r a) = bvec (esI k r a)) :
    (g.submatrix (wI k r) (wI k r))ᴴ * Hb k * g.submatrix (wI k r) (wI k r) = Hb k := by sorry
