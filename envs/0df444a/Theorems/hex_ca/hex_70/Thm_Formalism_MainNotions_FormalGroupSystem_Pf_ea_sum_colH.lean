-- Prove2me | Theorems.hex_ca.hex_70.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_sum_colH
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.ea_sum_colH
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:24:04.263409+00:00
-- url     : https://prove2.me/theorems/ca70067f-48dc-5e80-a91e-f321005fa764
-- title:
--   Pf: ea sum col H
-- statement:
--   The Pf construction uses the ea sum col H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaNuTwoLeOne.lean#L179-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaNuTwoLeOne.lean#L179-L200

import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Definitions.hex_51.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaNuTwoLeOne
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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.ea_sum_colH (h : Std p n' k1 t m c r TT a b lam0 w) {J : ℕ} (hJ1 : 1 ≤ J) (hJ : J ≤ m) (s : Fin n') :
    ((∑ x ∈ range (nu t lam0 w J s 1).toNat, ea_colH t lam0 w J s x : ℕ) : ℤ) =
      ∑ i ∈ Icc 1 (NN k1 t J), nu t lam0 w J s i := by sorry
