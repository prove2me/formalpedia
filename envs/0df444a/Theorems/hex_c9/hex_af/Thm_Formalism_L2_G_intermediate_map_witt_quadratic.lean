-- Prove2me | Theorems.hex_c9.hex_af.Thm_Formalism_L2_G_intermediate_map_witt_quadratic
-- name    : Formalism.L2.G.intermediate_map_witt_quadratic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:26:53.043257+00:00
-- url     : https://prove2.me/theorems/c9afb179-9082-5d6d-a085-62add1942ba4
-- title:
--   G: intermediate map witt quadratic
-- statement:
--   The G construction uses the intermediate map witt quadratic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/IntermediateMapWittQuadratic.lean#L248-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/IntermediateMapWittQuadratic.lean#L248-L252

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

theorem Formalism.L2.G.intermediate_map_witt_quadratic (L : IntermediateField (KO p n) (Om p n)) (a : W2 p n) :
    gL L (algebraMap (OO p n) L (algebraMap (W2 p n) (OO p n) a)) =
      algebraMap (K0 p) (Kc p) (algebraMap (WW p) (K0 p) (gWW p n a)) := by sorry
