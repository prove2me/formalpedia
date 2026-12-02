-- Prove2me | Theorems.hex_d7.hex_cc.Thm_Formalism_IndefR_Mult_goodPar_parW
-- name    : Formalism.IndefR.Mult.goodPar_parW
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T17:09:46.44233+00:00
-- url     : https://prove2.me/theorems/d7cc8db9-d712-50ce-9bff-8a639b5909a0
-- title:
--   Mult: good Par par W
-- statement:
--   The Mult construction uses the good Par par W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MultGood.lean#L198-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MultGood.lean#L198-L205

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

theorem Formalism.IndefR.Mult.goodPar_parW (D : D7) (W : HSp D) (τ : D.what₂.Tau)
    (hr : (W.sig (tauE D τ)).1 + (W.sig (tauE D τ)).2 = D.R.r) :
    GoodPar D.R.r (W.sig (tauE D τ)).1 (W.sig (tauE D τ)).2 (parW W (wtOf D W) τ) := by sorry
