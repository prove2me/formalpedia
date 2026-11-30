-- Prove2me | Theorems.hex_83.hex_1f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_card_up
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.card_up
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:20:50.326129+00:00
-- url     : https://prove2.me/theorems/831f2c3e-745e-5028-b845-9fc0ba02bef3
-- title:
--   Cnt: card up
-- statement:
--   The Cnt construction uses the card up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SmulPsiGUp.lean#L52-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SmulPsiGUp.lean#L52-L84

import Definitions.hex_37.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulMemLatOf
import Definitions.hex_48.hex_29.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_TypeIIDown
import Definitions.hex_8d.hex_23.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulPsiGUp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
open Formalism.MainNotions.G
variable {W Qq F : Type} [CommRing W] [Field Qq] [Algebra W Qq] [Field F] [Algebra W F] {n : ℕ}
  [IsDomain W] [IsPrincipalIdealRing W] [IsFractionRing W Qq]

theorem Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.card_up {p : ℕ} (h : Res (p : W) F) (g : Matrix (Fin n) (Fin n) Qq) (hg : IsUnit g.det)
    (U : Submodule F (Fin n → F)) :
    Nat.card (↥(LatOf (W := W) (gUp p g) U) ⧸ Submodule.comap (LatOf (W := W) (gUp p g) U).subtype (colSpan W g)) =
      Nat.card F ^ Module.finrank F U := by sorry
