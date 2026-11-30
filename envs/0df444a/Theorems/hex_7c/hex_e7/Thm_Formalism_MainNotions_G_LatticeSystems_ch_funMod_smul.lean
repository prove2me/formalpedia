-- Prove2me | Theorems.hex_7c.hex_e7.Thm_Formalism_MainNotions_G_LatticeSystems_ch_funMod_smul
-- name    : Formalism.MainNotions.G.LatticeSystems.ch_funMod_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:50:52.363749+00:00
-- url     : https://prove2.me/theorems/7ce7f131-3726-5103-9c61-7e0407f2110f
-- title:
--   Lattice Systems: ch fun Mod smul
-- statement:
--   The Lattice Systems construction uses the ch fun Mod smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L735-L748
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L735-L748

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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.ch_funMod_smul (G : GAtP p) (Hv Hv' : G.P.Tup → Submodule G.O G.P.Xsp) (c : G.O)
    (h : ∀ L, G.P.IsLatTup L → ∀ x ∈ Hv L, c • x ∈ Hv' L) (F : G.Fn) (hF : F ∈ G.funMod Hv) :
    c • F ∈ G.funMod Hv' := by sorry
