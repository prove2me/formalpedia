-- Prove2me | Theorems.hex_90.hex_ee.Thm_Formalism_L2_G_StabilizerCardinality_stab0Used_of_stab0
-- name    : Formalism.L2.G.StabilizerCardinality.stab0Used_of_stab0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:04:09.705066+00:00
-- url     : https://prove2.me/theorems/90ee5f93-4887-50c2-90ba-514b13cc084c
-- title:
--   Stabilizer Cardinality: stab0 Used of stab0
-- statement:
--   The Stabilizer Cardinality construction uses the stab0 Used of stab0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/StabilizerCount/StabiliserTrivialOfTiedChain.lean#L58-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/StabilizerCount/StabiliserTrivialOfTiedChain.lean#L58-L58

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_e0.hex_26.Def_Formalism_LocalToGlobal_HermitianColumns_TiedQC
import Definitions.hex_db.hex_e3.Def_Formalism_LocalToGlobal_GroupLattices_StabilizerCount_StabiliserTrivialOfTiedChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.StabilizerCardinality
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.G.StabilizerCardinality.stab0Used_of_stab0 (D : D7) (h : Formalism.MainNotions.OrbitPlaces.Stab0 D) : Stab0Used D := by sorry
