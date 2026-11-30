-- Prove2me | Theorems.hex_86.hex_3a.Thm_Formalism_MainNotions_G_LatticeSystems_yEnd_pow_apply
-- name    : Formalism.MainNotions.G.LatticeSystems.yEnd_pow_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T06:36:33.539332+00:00
-- url     : https://prove2.me/theorems/863a818e-9315-4dc8-a819-9b0352247b2f
-- title:
--   Lattice Systems: y End pow apply
-- statement:
--   The Lattice Systems construction uses the y End pow apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L588-L591
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L588-L591

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.yEnd_pow_apply (G : GAtP p) (v : Fin G.P.nV) (m : ℕ) (F : G.Fn) :
    (yEnd G v ^ m) F = (G.yv v)^[m] F := by sorry
