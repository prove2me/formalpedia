-- Prove2me | Theorems.hex_9f.hex_fe.Thm_Formalism_MainNotions_G_LatticeSystems_nt_scal
-- name    : Formalism.MainNotions.G.LatticeSystems.nt_scal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:39:25.446047+00:00
-- url     : https://prove2.me/theorems/9ffe8cf8-c114-4048-823b-76d71b69db8c
-- title:
--   Lattice Systems: nt scal
-- statement:
--   The Lattice Systems construction uses the nt scal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L947-L952
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L947-L952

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

theorem Formalism.MainNotions.G.LatticeSystems.nt_scal (G : GAtP p) (v : Fin G.P.nV) (A : ℤ) :
    algebraMap G.O G.Kf G.P.w ^ (-A) * ((p : G.Kf) ^ A * algebraMap G.O G.Kf G.P.w ^ (-A)) = 1 := by sorry
