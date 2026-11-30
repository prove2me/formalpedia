-- Prove2me | Theorems.hex_91.hex_ef.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_D_ge_al
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.D_ge_al
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:25:06.73046+00:00
-- url     : https://prove2.me/theorems/91efd65d-6cf8-59a6-9a6b-adc24d4dc3a3
-- title:
--   Pf: D ge al
-- statement:
--   The Pf construction uses the D ge al property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L395-L406
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L395-L406

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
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
variable {n' k1 : ℕ} {p t m c r : ℕ} {TT : Finset (Fin n')} {a b : Fin n' → ℤ}
  {lam0 : Fin n' → Fin (k1 + 1) → ℤ} {w : ℕ → Fin n' → ℤ}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.D_ge_al (h : Std p n' k1 t m c r TT a b lam0 w) (s : Fin n') :
    al TT lam0 s ≤ ∑ i ∈ Icc 1 r, lamI lam0 s i + (r : ℤ) * w 1 s := by sorry
