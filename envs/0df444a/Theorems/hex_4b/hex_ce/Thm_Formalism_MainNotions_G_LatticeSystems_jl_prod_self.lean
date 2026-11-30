-- Prove2me | Theorems.hex_4b.hex_ce.Thm_Formalism_MainNotions_G_LatticeSystems_jl_prod_self
-- name    : Formalism.MainNotions.G.LatticeSystems.jl_prod_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:51:25.241148+00:00
-- url     : https://prove2.me/theorems/4bcebcb8-bf97-43c1-ba11-6669d873fd4b
-- title:
--   Lattice Systems: jl prod self
-- statement:
--   The Lattice Systems construction uses the jl prod self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3839-L3843
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3839-L3843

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

theorem Formalism.MainNotions.G.LatticeSystems.jl_prod_self (G : GAtP p) (v : Fin G.P.nV) (f : ∀ u, Pol G u) :
    ∏ u, G.P.vEmb u (f u) = G.P.vEmb v (f v) * ∏ u ∈ Finset.univ \ {v}, G.P.vEmb u (f u) := by sorry
