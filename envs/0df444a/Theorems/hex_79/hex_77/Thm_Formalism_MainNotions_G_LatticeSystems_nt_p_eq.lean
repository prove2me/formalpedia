-- Prove2me | Theorems.hex_79.hex_77.Thm_Formalism_MainNotions_G_LatticeSystems_nt_p_eq
-- name    : Formalism.MainNotions.G.LatticeSystems.nt_p_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T06:15:27.528689+00:00
-- url     : https://prove2.me/theorems/7977e409-585f-4f59-b8c6-2b5268ac44e8
-- title:
--   Lattice Systems: nt p eq
-- statement:
--   The Lattice Systems construction uses the nt p eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L944-L945
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L944-L945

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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.nt_p_eq (G : GAtP p) (v : Fin G.P.nV) : (p : G.Kf) = algebraMap G.O G.Kf G.P.w ^ 2 := by sorry
