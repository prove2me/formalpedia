-- Prove2me | Theorems.hex_51.hex_a3.Thm_Formalism_L2_G_StabilizerCardinality_card_stab0_of_equiv
-- name    : Formalism.L2.G.StabilizerCardinality.card_stab0_of_equiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:32:49.142719+00:00
-- url     : https://prove2.me/theorems/51a368c6-4e21-5213-8836-313740b72561
-- title:
--   Stabilizer Cardinality: card stab0 of equiv
-- statement:
--   The Stabilizer Cardinality construction uses the card stab0 of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/StabilizerCount/StabiliserTrivialOfTiedChain.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/StabilizerCount/StabiliserTrivialOfTiedChain.lean#L31-L37

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_e0.hex_26.Def_Formalism_LocalToGlobal_HermitianColumns_TiedQC
import Definitions.hex_db.hex_e3.Def_Formalism_LocalToGlobal_GroupLattices_StabilizerCount_StabiliserTrivialOfTiedChain
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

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

theorem Formalism.L2.G.StabilizerCardinality.card_stab0_of_equiv (D : D7) (lev : LevelData D) (u : D.what₂.Word) (μ : D.what₂.Tup)
    (e : (D.mem u).C.cls 0 ≃ (D.chTw u μ).cls 0) (s : ∀ c, Nonempty ((D.mem u).C.stab 0 c ≃* (D.chTw u μ).stab 0 (e c)))
    (c : (D.chTw u μ).cls 0) : Nat.card ((D.chTw u μ).stab 0 c) = 1 := by sorry
