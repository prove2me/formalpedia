-- Prove2me | Theorems.hex_a4.hex_f3.Thm_Formalism_DworkPowerSeriesWeights_asmA_dTop_odd
-- name    : Formalism.DworkPowerSeriesWeights.asmA_dTop_odd
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:54:22.711531+00:00
-- url     : https://prove2.me/theorems/a4f3ef9b-2883-499d-839f-9ac71b78ecde
-- title:
--   Dwork Power Series Weights: asm A d Top odd
-- statement:
--   The Dwork Power Series Weights construction uses the asm A d Top odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/GaussJetProofs/CapacityLeReachCapacity.lean#L188-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/GaussJetProofs/CapacityLeReachCapacity.lean#L188-L206

import Definitions.hex_e3.hex_27.Def_Formalism_GaussJetBounds_GenLogInverse
import Definitions.hex_e1.hex_c8.Def_Formalism_GaussJetBounds_StatementA
import Definitions.hex_85.hex_8a.Def_Formalism_IncomingBounds_FlowDegreeBounds_PadicValFactorialRatioProd
import Definitions.hex_76.hex_15.Def_Formalism_GaussJetBounds_GaussJetProofs_CapacityLeReachCapacity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.DworkPowerSeriesWeights
open Formalism.IncomingBounds

theorem Formalism.DworkPowerSeriesWeights.asmA_dTop_odd {d : ℕ} [NeZero d] (TT : Finset (ZMod d)) (s : ZMod d) (e : ℕ)
    (h : dTop d TT s = (e : ℕ∞)) : Odd e := by sorry
