-- Prove2me | Theorems.hex_b3.hex_9f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_clExp_eq
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.clExp_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:24:51.649115+00:00
-- url     : https://prove2.me/theorems/b39fc714-9238-5fe4-b8fd-28c35b306adc
-- title:
--   Pf: cl Exp eq
-- statement:
--   The Pf construction uses the cl Exp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L416-L424
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L416-L424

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.clExp_eq (j l : ℕ) (hl : l ≤ r) :
    clExp t r lam0 w j l =
      ∑ s ∈ univ.filter (fun s : Fin n' => ¬ IsOddPos s),
        (∑ i ∈ Icc 1 r, lamI lam0 s i - ∑ i ∈ Icc 1 (r - l), lamI lam0 s i + (l : ℤ) * w 1 s) +
      ((n' / 2 : ℕ) : ℤ) * l * ((NN k1 t j : ℤ) - 2 * r + l - t) := by sorry
