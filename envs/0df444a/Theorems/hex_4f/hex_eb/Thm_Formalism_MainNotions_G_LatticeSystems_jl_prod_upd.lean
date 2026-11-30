-- Prove2me | Theorems.hex_4f.hex_eb.Thm_Formalism_MainNotions_G_LatticeSystems_jl_prod_upd
-- name    : Formalism.MainNotions.G.LatticeSystems.jl_prod_upd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:34:09.428056+00:00
-- url     : https://prove2.me/theorems/4feb7a25-4c18-5ee4-b33a-f28c8bf680d5
-- title:
--   Lattice Systems: jl prod upd
-- statement:
--   The Lattice Systems construction uses the jl prod upd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3828-L3837
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3828-L3837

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
open Pointwise
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.jl_prod_upd (G : GAtP p) (v : Fin G.P.nV) (f : ∀ u, Pol G u) (y : Pol G v) :
    ∏ u, G.P.vEmb u (Function.update f v y u) =
      G.P.vEmb v y * ∏ u ∈ Finset.univ \ {v}, G.P.vEmb u (f u) := by sorry
