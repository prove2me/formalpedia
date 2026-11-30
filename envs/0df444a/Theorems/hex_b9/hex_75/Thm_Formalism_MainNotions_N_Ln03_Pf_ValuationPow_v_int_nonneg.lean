-- Prove2me | Theorems.hex_b9.hex_75.Thm_Formalism_MainNotions_N_Ln03_Pf_ValuationPow_v_int_nonneg
-- name    : Formalism.MainNotions.N.Ln03.Pf.ValuationPow.v_int_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:24:30.924081+00:00
-- url     : https://prove2.me/theorems/b975ebda-dd4e-48f0-998d-6c9ce5f1fd6f
-- title:
--   Valuation Pow: v int nonneg
-- statement:
--   The Valuation Pow construction uses the v int nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/VSumPowNonneg.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/VSumPowNonneg.lean#L18-L24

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

theorem Formalism.MainNotions.N.Ln03.Pf.ValuationPow.v_int_nonneg (a : ℤ) : (0 : WithTop ℚ) ≤ v (a : LL) := by sorry
