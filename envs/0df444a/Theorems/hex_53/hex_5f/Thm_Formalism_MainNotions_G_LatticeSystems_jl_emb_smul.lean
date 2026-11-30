-- Prove2me | Theorems.hex_53.hex_5f.Thm_Formalism_MainNotions_G_LatticeSystems_jl_emb_smul
-- name    : Formalism.MainNotions.G.LatticeSystems.jl_emb_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:34:04.366056+00:00
-- url     : https://prove2.me/theorems/535f8095-4a3c-5f27-bd22-842fd4eea4d3
-- title:
--   Lattice Systems: jl emb smul
-- statement:
--   The Lattice Systems construction uses the jl emb smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3845-L3847
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3845-L3847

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

theorem Formalism.MainNotions.G.LatticeSystems.jl_emb_smul (G : GAtP p) (v : Fin G.P.nV) (c : G.O) (y : Pol G v) :
    G.P.vEmb v (c • y) = c • G.P.vEmb v y := by sorry
