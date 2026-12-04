-- Prove2me | Theorems.hex_97.hex_50.Thm_Formalism_MainNotions_DIV_HookProducts_RBCompl3_abs_kerPlace_sub_le
-- name    : Formalism.MainNotions.DIV.HookProducts.RBCompl3.abs_kerPlace_sub_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:16:10.403488+00:00
-- url     : https://prove2.me/theorems/97508a34-ac82-5a48-8123-dc547ec08637
-- title:
--   RBCompl3: abs ker Place sub le
-- statement:
--   The RBCompl3 construction uses the abs ker Place sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/AbsPhFSubLeOfLe.lean#L91-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/AbsPhFSubLeOfLe.lean#L91-L153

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

theorem Formalism.MainNotions.DIV.HookProducts.RBCompl3.abs_kerPlace_sub_le (D : D7) (L : SizeData₂ D) (u u' : D.what₂.Word) (i : ℕ) (hi : i < D.R.m)
    (τ : D.what₂.Tau) (M : ℝ) (hM1 : 1 ≤ M) (hM : L.Sc + DV.wSz D (i + 1) τ ≤ M) :
    |DV.kerPlace D L u (i + 1) τ - DV.kerPlace D L u' (i + 1) τ| ≤
      (D.R.k : ℝ) * (L.Sc * (Real.log M + |L.logOm|)) := by sorry
