-- Prove2me | Theorems.hex_c1.hex_c1.Thm_Formalism_MainNotions_G_LatticeSystems_ch_w_smul
-- name    : Formalism.MainNotions.G.LatticeSystems.ch_w_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:33:39.053049+00:00
-- url     : https://prove2.me/theorems/c1c10f29-a187-5837-90b5-0d1eefcaa703
-- title:
--   Lattice Systems: ch w smul
-- statement:
--   The Lattice Systems construction uses the ch w smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L843-L846
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L843-L846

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

theorem Formalism.MainNotions.G.LatticeSystems.ch_w_smul (G : GAtP p) {X : Type*} [AddCommGroup X] [Module G.Kf X] [Module G.O X]
    [IsScalarTower G.O G.Kf X] (t : ℕ) (x : X) :
    G.P.w ^ t • x = (algebraMap G.O G.Kf G.P.w ^ (t : ℤ)) • x := by sorry
