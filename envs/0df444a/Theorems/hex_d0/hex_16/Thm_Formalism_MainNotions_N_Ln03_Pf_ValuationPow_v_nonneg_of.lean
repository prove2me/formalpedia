-- Prove2me | Theorems.hex_d0.hex_16.Thm_Formalism_MainNotions_N_Ln03_Pf_ValuationPow_v_nonneg_of
-- name    : Formalism.MainNotions.N.Ln03.Pf.ValuationPow.v_nonneg_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:20:50.339705+00:00
-- url     : https://prove2.me/theorems/d01616db-0464-4fcb-ad53-b8ea4b87c4d6
-- title:
--   Valuation Pow: v nonneg of
-- statement:
--   The Valuation Pow construction uses the v nonneg of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/VSumPowNonneg.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/VSumPowNonneg.lean#L62-L65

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

theorem Formalism.MainNotions.N.Ln03.Pf.ValuationPow.v_nonneg_of (w : LL) (hw : 0 < v (w - 1)) : (0 : WithTop ℚ) ≤ v w := by sorry
