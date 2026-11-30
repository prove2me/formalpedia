-- Prove2me | Theorems.hex_4d.hex_a1.Thm_Formalism_MainNotions_LemmaBAlt_column_kernel_components_integral
-- name    : Formalism.MainNotions.LemmaBAlt.column_kernel_components_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:52:25.371315+00:00
-- url     : https://prove2.me/theorems/4da15777-7ccf-5d2a-a210-fc5c33f9c3c6
-- title:
--   Lemma BAlt: column kernel components integral
-- statement:
--   The Lemma BAlt construction uses the column kernel components integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColumnKernelComponentsIntegral.lean#L125-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColumnKernelComponentsIntegral.lean#L125-L128

import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable (p f : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF p f) O] {N k : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.column_kernel_components_integral (LL : LiftLetters (Fin N)) (g : Matrix (Fin k) (Fin k) (WF p f)) (hg : IsGLW g) (z : ℤ)
    (mu : Fin (N + 1) → Fin k → ℤ) (c : ℤ) (J : Finset (Fin k)) : InA (KKc p f (O := O) LL g z mu c J) := by sorry
