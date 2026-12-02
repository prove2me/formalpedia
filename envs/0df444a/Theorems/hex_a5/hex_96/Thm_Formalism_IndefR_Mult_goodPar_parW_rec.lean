-- Prove2me | Theorems.hex_a5.hex_96.Thm_Formalism_IndefR_Mult_goodPar_parW_rec
-- name    : Formalism.IndefR.Mult.goodPar_parW_rec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:28:38.709926+00:00
-- url     : https://prove2.me/theorems/a596e90f-eaf3-500a-8b6f-f554242b23d0
-- title:
--   Mult: good Par par W rec
-- statement:
--   The Mult construction uses the good Par par W rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MultGood.lean#L207-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MultGood.lean#L207-L215

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_62.hex_87.Def_Formalism_LocalToGlobal_HeckeThetaElements_DefsWt
import Definitions.hex_12.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_MultGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta
open Formalism Formalism.IndefR Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.IndefR.Mult.goodPar_parW_rec (D : D7) (j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ D.R.m) :
    ∀ τ, GoodPar (D.sp.W j).rank ((D.sp.W j).sig (tauE D τ)).1 ((D.sp.W j).sig (tauE D τ)).2
      (parW (D.sp.W j) (wtOf D (D.sp.W j)) τ) := by sorry
