-- Prove2me | Theorems.hex_66.hex_41.Thm_Formalism_L2_Pj_exists_par_pins_of_rec
-- name    : Formalism.L2.Pj.exists_par_pins_of_rec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:46:29.18724+00:00
-- url     : https://prove2.me/theorems/66410871-dac1-5ce4-981b-a549931f383a
-- title:
--   Pj: exists par pins of rec
-- statement:
--   The Pj construction uses the exists par pins of rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ExistsParPinsOfRec.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ExistsParPinsOfRec.lean#L8-L11

import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_5d.hex_39.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParPinsOfRec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.BasicNotions

theorem Formalism.L2.Pj.exists_par_pins_of_rec (D : D7) (hF : OFull D) (hz : OZeta D) (hN : ReciprocityTheory.ChartRestriction.G.Geo.Tor.N1ab) :
    ∃ Q : Par D, Q.Pins := by sorry
