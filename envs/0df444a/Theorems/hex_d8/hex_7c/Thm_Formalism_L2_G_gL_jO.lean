-- Prove2me | Theorems.hex_d8.hex_7c.Thm_Formalism_L2_G_gL_jO
-- name    : Formalism.L2.G.gL_jO
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:18:22.148045+00:00
-- url     : https://prove2.me/theorems/d87c42e5-ce20-5a25-90f1-6634bde9621d
-- title:
--   G: g L j O
-- statement:
--   The G construction uses the g L j O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/IntermediateMapWittQuadratic.lean#L254-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/IntermediateMapWittQuadratic.lean#L254-L258

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_64.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_CharZeroWittQuadratic
import Definitions.hex_70.hex_93.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IntermediateMapWittQuadratic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.FormalGroupSystem IsLocalRing IntermediateField Polynomial
variable (p : ℕ) [hp : Fact p.Prime]
variable (n : ℕ)
variable {p n}

theorem Formalism.L2.G.gL_jO (L : IntermediateField (KO p n) (Om p n)) (a : WQ p n) :
    gL L (algebraMap (OO p n) L (jO p n a)) =
      algebraMap (K0 p) (Kc p) (algebraMap (WW p) (K0 p) (gWW p n (jW p n a))) := by sorry
