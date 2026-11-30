-- Prove2me | Theorems.hex_91.hex_81.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_gam_nonneg
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.gam_nonneg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:29:47.584697+00:00
-- url     : https://prove2.me/theorems/91814ae7-e245-5b11-9b2a-995454fcb69c
-- title:
--   Pf: gam nonneg
-- statement:
--   The Pf construction uses the gam nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/RelativePresentationOfD7.lean#L53-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/RelativePresentationOfD7.lean#L53-L58

import Definitions.hex_16.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PlaceB
import Definitions.hex_09.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RelativePresentationOfD7
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p n' k1 t m c r : ℕ} {TT : Finset (Fin n')} {a b : Fin n' → ℤ} {lam0 : Fin n' → Fin (k1 + 1) → ℤ}
  {w : ℕ → Fin n' → ℤ}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.gam_nonneg (h : Std p n' k1 t m c r TT a b lam0 w) : 0 ≤ gam p := by sorry
