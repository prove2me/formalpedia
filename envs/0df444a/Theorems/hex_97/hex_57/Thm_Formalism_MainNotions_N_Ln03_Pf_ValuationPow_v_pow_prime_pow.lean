-- Prove2me | Theorems.hex_97.hex_57.Thm_Formalism_MainNotions_N_Ln03_Pf_ValuationPow_v_pow_prime_pow
-- name    : Formalism.MainNotions.N.Ln03.Pf.ValuationPow.v_pow_prime_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:24:46.098801+00:00
-- url     : https://prove2.me/theorems/9757d60e-51f5-45eb-8889-5b37ba0a9faf
-- title:
--   Valuation Pow: v pow prime pow
-- statement:
--   The Valuation Pow construction uses the v pow prime pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/VSumPowNonneg.lean#L196-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/VSumPowNonneg.lean#L196-L220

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

theorem Formalism.MainNotions.N.Ln03.Pf.ValuationPow.v_pow_prime_pow (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (hvp : v (p : LL) = 1) (w : LL) (c : ℚ)
    (hc : 1 ≤ c) (hw : v (w - 1) = (c : WithTop ℚ)) (a : ℕ) :
    v (w ^ (p ^ a) - 1) = ((c + a : ℚ) : WithTop ℚ) := by sorry
