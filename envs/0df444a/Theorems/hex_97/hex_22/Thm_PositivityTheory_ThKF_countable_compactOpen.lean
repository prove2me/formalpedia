-- Prove2me | Theorems.hex_97.hex_22.Thm_PositivityTheory_ThKF_countable_compactOpen
-- name    : PositivityTheory.ThKF.countable_compactOpen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:34:42.762561+00:00
-- url     : https://prove2.me/theorems/9722362e-66ee-52d2-b862-f0482475c833
-- title:
--   Th KF: countable compact Open
-- statement:
--   The Th KF construction uses the countable compact Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/CountableCompactOpen.lean#L65-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/CountableCompactOpen.lean#L65-L75

import Definitions.hex_a1.hex_8e.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsPureML
import Definitions.hex_dd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DixmierCommutantScalar
import Definitions.hex_48.hex_38.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CountableCompactOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF

theorem PositivityTheory.ThKF.countable_compactOpen (Y : Type) [TopologicalSpace Y] [SecondCountableTopology Y] :
    {K : Set Y | IsCompact K ∧ IsOpen K}.Countable := by sorry
