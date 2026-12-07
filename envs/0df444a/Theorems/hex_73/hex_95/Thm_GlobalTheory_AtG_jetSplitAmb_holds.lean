-- Prove2me | Theorems.hex_73.hex_95.Thm_GlobalTheory_AtG_jetSplitAmb_holds
-- name    : GlobalTheory.AtG.jetSplitAmb_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:25:17.012714+00:00
-- url     : https://prove2.me/theorems/73954a82-4e31-51f8-b0c3-26c84ec9a628
-- title:
--   At G: jet Split Amb holds
-- statement:
--   The At G construction uses the jet Split Amb holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/JetTableBoundSplitPrime.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/JetTableBoundSplitPrime.lean#L7-L9

import Mathlib
import Definitions.hex_82.hex_15.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetSplitAmb
import Definitions.hex_44.hex_2d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetTableBoundSplitPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AtG

theorem GlobalTheory.AtG.jetSplitAmb_holds : JetSplitAmb := by sorry
