-- Prove2me | Theorems.hex_ce.hex_a4.Thm_Formalism_L2_G_StabilizerCardinality_stab0Used_iff
-- name    : Formalism.L2.G.StabilizerCardinality.stab0Used_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:04:14.171628+00:00
-- url     : https://prove2.me/theorems/cea4e49c-b121-5528-bc2a-b6c0f05f00de
-- title:
--   Stabilizer Cardinality: stab0 Used iff
-- statement:
--   The Stabilizer Cardinality construction uses the stab0 Used iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/StabilizerCount/StabiliserTrivialOfTiedChain.lean#L56-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/StabilizerCount/StabiliserTrivialOfTiedChain.lean#L56-L56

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

theorem Formalism.L2.G.StabilizerCardinality.stab0Used_iff (D : D7) : Stab0Used D ↔ Formalism.MainNotions.OrbitPlaces.Stab0 D := by sorry
