-- Prove2me | Theorems.hex_4f.hex_c9.Thm_Formalism_MainNotions_DIV_HookProducts_RBCompl3_abs_nuRow_sub_le
-- name    : Formalism.MainNotions.DIV.HookProducts.RBCompl3.abs_nuRow_sub_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:15:22.4003+00:00
-- url     : https://prove2.me/theorems/4fc9929e-e445-5cb8-8854-2e0357a47990
-- title:
--   RBCompl3: abs nu Row sub le
-- statement:
--   The RBCompl3 construction uses the abs nu Row sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/AbsPhFSubLeOfLe.lean#L68-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/AbsPhFSubLeOfLe.lean#L68-L75

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_17.hex_4d.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AbsPhFSubLeOfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.RBCompl3
open Formalism.BasicNotions

theorem Formalism.MainNotions.DIV.HookProducts.RBCompl3.abs_nuRow_sub_le (D : D7) (L : SizeData₂ D) (u u' : D.what₂.Word) (j : ℕ) (τ : D.what₂.Tau) (r : ℕ)
    (hr : 1 ≤ r ∧ r + 1 < D.R.k) : |DV.nuRow D u j τ r - DV.nuRow D u' j τ r| ≤ L.Sc := by sorry
