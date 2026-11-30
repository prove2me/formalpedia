-- Prove2me | Theorems.hex_69.hex_29.Thm_Formalism_MainNotions_G_LatticeSystems_kp_p_ne_zero
-- name    : Formalism.MainNotions.G.LatticeSystems.kp_p_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:07:41.179058+00:00
-- url     : https://prove2.me/theorems/6929cacd-f28f-43f6-97fa-56f3802c1279
-- title:
--   Lattice Systems: kp p ne zero
-- statement:
--   The Lattice Systems construction uses the kp p ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L358-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L358-L368

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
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
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G

theorem Formalism.MainNotions.G.LatticeSystems.kp_p_ne_zero {p : ℕ} (G : GAtP p) (v : Fin G.P.nV) : algebraMap G.O G.Kf (p : G.O) ≠ 0 := by sorry
