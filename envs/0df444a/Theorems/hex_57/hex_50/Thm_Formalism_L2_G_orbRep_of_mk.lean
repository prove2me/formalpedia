-- Prove2me | Theorems.hex_57.hex_50.Thm_Formalism_L2_G_orbRep_of_mk
-- name    : Formalism.L2.G.orbRep_of_mk
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:46:53.439968+00:00
-- url     : https://prove2.me/theorems/5750ef97-240f-5c79-a9fb-c765024b3f47
-- title:
--   G: orb Rep of mk
-- statement:
--   The G construction uses the orb Rep of mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/SecPsiMulPow.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/SecPsiMulPow.lean#L30-L35

import Mathlib
import Definitions.hex_7d.hex_df.Def_Formalism_FrobeniusOrbits_Statement
import Definitions.hex_42.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_UnramifiedQuadraticSetting
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_c0.hex_df.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_SecPsiMulPow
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
open Formalism.MainNotions.G
variable {G : Type} [Group G] [Finite G] [OrbSec G] (z : G)

theorem Formalism.L2.G.orbRep_of_mk (v : Fin (nOrb z)) (g : G) (h : (QuotientGroup.mk g : G ⧸ Subgroup.zpowers z) = orbEquiv z v) :
    orbRep z v = OrbSec.sec z g := by sorry
