-- Prove2me | Theorems.hex_83.hex_47.Thm_Formalism_MainNotions_G_LatticeSystems_jl_mem_tenV
-- name    : Formalism.MainNotions.G.LatticeSystems.jl_mem_tenV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:48:27.776535+00:00
-- url     : https://prove2.me/theorems/83472cdd-e99d-5723-a41b-151b4ee9cd08
-- title:
--   Lattice Systems: jl mem ten V
-- statement:
--   The Lattice Systems construction uses the jl mem ten V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3849-L3861
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3849-L3861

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

theorem Formalism.MainNotions.G.LatticeSystems.jl_mem_tenV (G : GAtP p) (v : Fin G.P.nV) (M : ∀ u, Submodule G.O (Pol G u)) (f : ∀ u, Pol G u)
    (y : Pol G v) (hy : y ∈ M v) (hf : ∀ u, u ≠ v → f u ∈ M u) :
    G.P.vEmb v y * ∏ u ∈ Finset.univ \ {v}, G.P.vEmb u (f u) ∈ G.P.tenV M := by sorry
