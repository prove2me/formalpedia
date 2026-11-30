-- Prove2me | Theorems.hex_c8.hex_4b.Thm_Formalism_MainNotions_S_Inh_upper_block_restrict_down_eq
-- name    : Formalism.MainNotions.S.Inh.upper_block_restrict_down_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:38:10.791129+00:00
-- url     : https://prove2.me/theorems/c84b3308-2bb9-5a26-b582-a18c95e60b1c
-- title:
--   Inh: upper block restrict down eq
-- statement:
--   The Inh construction uses the upper block restrict down eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L448-L463
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L448-L463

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
variable (k0 r : ℕ) (Hp Hq : Type) [NormedAddCommGroup Hp] [InnerProductSpace ℂ Hp] [FiniteDimensional ℂ Hp]
    [NormedAddCommGroup Hq] [InnerProductSpace ℂ Hq] [FiniteDimensional ℂ Hq]
    (σ : Matrix (Fin (k0 + 1)) (Fin (k0 + 1)) ℂ → (Hp →L[ℂ] Hp))
    (σ' : Matrix (Fin (k0 + 1)) (Fin (k0 + 1)) ℂ → (Hq →L[ℂ] Hq))

theorem Formalism.MainNotions.S.Inh.upper_block_restrict_down_eq (i r' : ℕ) (h : i + r' = r) (g : Mat k0 r') :
    upperBlockOfMatrix k0 r (fun p q => ιLev (k0 + 1) i r' g (Fin.cast (by omega) p) (Fin.cast (by omega) q)) =
      upperBlockOfMatrix k0 r' g := by sorry
