-- Prove2me | Theorems.hex_95.hex_19.Thm_Formalism_L2_G_StabilizerCardinality_card_stabiliser_reference_tuple
-- name    : Formalism.L2.G.StabilizerCardinality.card_stabiliser_reference_tuple
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T19:58:18.45185+00:00
-- url     : https://prove2.me/theorems/951966af-ce2c-51e8-a356-031d75d784e8
-- title:
--   Stabilizer Cardinality: card stabiliser reference tuple
-- statement:
--   The Stabilizer Cardinality construction uses the card stabiliser reference tuple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/StabilizerCount/StabiliserTrivialOfTiedChain.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/StabilizerCount/StabiliserTrivialOfTiedChain.lean#L26-L29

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

theorem Formalism.L2.G.StabilizerCardinality.card_stabiliser_reference_tuple (D : D7) (lev : LevelData D) (u : D.what₂.Word) :
    ∀ c : (D.chTw u D.what₂.mu0).cls 0, Nat.card ((D.chTw u D.what₂.mu0).stab 0 c) = 1 := by sorry
