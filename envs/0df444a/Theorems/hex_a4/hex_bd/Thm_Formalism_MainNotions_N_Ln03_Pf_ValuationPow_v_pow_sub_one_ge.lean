-- Prove2me | Theorems.hex_a4.hex_bd.Thm_Formalism_MainNotions_N_Ln03_Pf_ValuationPow_v_pow_sub_one_ge
-- name    : Formalism.MainNotions.N.Ln03.Pf.ValuationPow.v_pow_sub_one_ge
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:20:43.9556+00:00
-- url     : https://prove2.me/theorems/a4bd3663-1a45-57cc-a343-076dad6f9da9
-- title:
--   Valuation Pow: v pow sub one ge
-- statement:
--   The Valuation Pow construction uses the v pow sub one ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/VSumPowNonneg.lean#L87-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/VSumPowNonneg.lean#L87-L90

import Mathlib
import Definitions.hex_51.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_VSumPowNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf Formalism.MainNotions.N.Ln03.Pf.ValuationPow
open Finset
variable {LL : Type} [Field LL] (v : AddValuation LL (WithTop ℚ))

theorem Formalism.MainNotions.N.Ln03.Pf.ValuationPow.v_pow_sub_one_ge (w : LL) (hw : (0 : WithTop ℚ) ≤ v w) (i : ℕ) :
    v (w - 1) ≤ v (w ^ i - 1) := by sorry
