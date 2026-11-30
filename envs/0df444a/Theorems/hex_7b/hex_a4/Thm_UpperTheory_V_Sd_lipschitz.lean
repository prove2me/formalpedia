-- Prove2me | Theorems.hex_7b.hex_a4.Thm_UpperTheory_V_Sd_lipschitz
-- name    : UpperTheory.V.Sd.lipschitz
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:23:23.98596+00:00
-- url     : https://prove2.me/theorems/7ba48765-5a2e-45b8-8566-f9f77b4a5a12
-- title:
--   Sd: lipschitz
-- statement:
--   The Sd construction uses the lipschitz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/Lipschitz.lean#L197-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/Lipschitz.lean#L197-L204

import Definitions.hex_85.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ConstSmall
import Definitions.hex_97.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_Lipschitz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Filter Topology

theorem UpperTheory.V.Sd.lipschitz :
    UpperTheory.V.Sd.Lipschitz := by sorry
