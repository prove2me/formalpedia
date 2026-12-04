-- Prove2me | Theorems.hex_67.hex_93.Thm_Formalism_L2_G_StabilizerCardinality_stabiliser_trivial_of_tie
-- name    : Formalism.L2.G.StabilizerCardinality.stabiliser_trivial_of_tie
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:09:17.947481+00:00
-- url     : https://prove2.me/theorems/6793e245-239a-5ab0-a4c5-1aa202e36e75
-- title:
--   Stabilizer Cardinality: stabiliser trivial of tie
-- statement:
--   The Stabilizer Cardinality construction uses the stabiliser trivial of tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/StabilizerCount/StabiliserTrivialOfTiedChain.lean#L60-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/StabilizerCount/StabiliserTrivialOfTiedChain.lean#L60-L61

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

theorem Formalism.L2.G.StabilizerCardinality.stabiliser_trivial_of_tie (D : D7) (lev : LevelData D) (hT : TwStab0Tie D) : Formalism.MainNotions.OrbitPlaces.Stab0 D := by sorry
