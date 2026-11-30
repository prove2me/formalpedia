-- Prove2me | Theorems.hex_71.hex_a9.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_card_one
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.ea_card_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:26:07.572052+00:00
-- url     : https://prove2.me/theorems/71a9434a-7225-52b7-8678-ee57a986fbb4
-- title:
--   Pf: ea card one
-- statement:
--   The Pf construction uses the ea card one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaNuTwoLeOne.lean#L156-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaNuTwoLeOne.lean#L156-L177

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.ea_card_one (h : Std p n' k1 t m c r TT a b lam0 w) {J : ℕ} (hJ1 : 1 ≤ J) (hJ : J ≤ m) (s : Fin n') :
    (((range (nu t lam0 w J s 1).toNat).filter fun x => ea_colH t lam0 w J s x = 1).card : ℤ) =
      lamI lam0 s 1 - lamI lam0 s 2 := by sorry
