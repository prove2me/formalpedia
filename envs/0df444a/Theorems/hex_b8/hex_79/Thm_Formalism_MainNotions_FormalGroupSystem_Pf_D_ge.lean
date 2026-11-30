-- Prove2me | Theorems.hex_b8.hex_79.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_D_ge
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.D_ge
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:25:28.828203+00:00
-- url     : https://prove2.me/theorems/b879ead1-f709-56b1-bf22-372afc75ccdc
-- title:
--   Pf: D ge
-- statement:
--   The Pf construction uses the D ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L381-L393
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L381-L393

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.D_ge (h : Std p n' k1 t m c r TT a b lam0 w) (s : Fin n') (l : ℕ) (hl : l ≤ r) :
    -(l : ℤ) * w 1 s ≤ ∑ i ∈ Icc 1 r, lamI lam0 s i - ∑ i ∈ Icc 1 (r - l), lamI lam0 s i := by sorry
