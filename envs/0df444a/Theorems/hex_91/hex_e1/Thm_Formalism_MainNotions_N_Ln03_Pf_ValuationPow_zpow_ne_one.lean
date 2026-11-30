-- Prove2me | Theorems.hex_91.hex_e1.Thm_Formalism_MainNotions_N_Ln03_Pf_ValuationPow_zpow_ne_one
-- name    : Formalism.MainNotions.N.Ln03.Pf.ValuationPow.zpow_ne_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:35:53.813363+00:00
-- url     : https://prove2.me/theorems/91e1ee2f-9a0b-5317-a6b0-76c04fc097bb
-- title:
--   Valuation Pow: zpow ne one
-- statement:
--   The Valuation Pow construction uses the zpow ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/VSumPowNonneg.lean#L263-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/VSumPowNonneg.lean#L263-L271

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

theorem Formalism.MainNotions.N.Ln03.Pf.ValuationPow.zpow_ne_one (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (hvp : v (p : LL) = 1) (u : LL)
    (hu : v (u - 1) = 1) (k : ℤ) (hk : k ≠ 0) : u ^ k ≠ 1 := by sorry
