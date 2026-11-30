-- Prove2me | Theorems.hex_be.hex_4f.Thm_UpperTheory_V_Sd_finDim
-- name    : UpperTheory.V.Sd.finDim
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:35:28.840939+00:00
-- url     : https://prove2.me/theorems/be4f1a30-4ff8-5b47-aac3-893d1c20dfc2
-- title:
--   Sd: fin Dim
-- statement:
--   The Sd construction uses the fin Dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/FinDim.lean#L106-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/FinDim.lean#L106-L132

import Definitions.hex_85.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ConstSmall
import Definitions.hex_f0.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_FinDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CongruenceSubgroup UpperHalfPlane UpperTheory.V.Af Filter Asymptotics Function
open scoped MatrixGroups ModularForm Topology

theorem UpperTheory.V.Sd.finDim :
    UpperTheory.V.Sd.FinDim := by sorry
