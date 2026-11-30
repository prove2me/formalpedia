-- Prove2me | Theorems.hex_b3.hex_d5.Thm_Formalism_MainNotions_N_Ln03_Pf_ValuationPow_v_nat_eq_zero
-- name    : Formalism.MainNotions.N.Ln03.Pf.ValuationPow.v_nat_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:24:34.685602+00:00
-- url     : https://prove2.me/theorems/b3d59966-56de-4b47-b4bc-a1a8ca175249
-- title:
--   Valuation Pow: v nat eq zero
-- statement:
--   The Valuation Pow construction uses the v nat eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/VSumPowNonneg.lean#L40-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/VSumPowNonneg.lean#L40-L60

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

theorem Formalism.MainNotions.N.Ln03.Pf.ValuationPow.v_nat_eq_zero (p : ℕ) (hp : p.Prime) (hvp : 0 < v (p : LL)) (m : ℕ) (hm : ¬ p ∣ m) :
    v (m : LL) = 0 := by sorry
