-- Prove2me | Theorems.hex_68.hex_41.Thm_P2M_Formalism_MainNotions_G_LatticeSystems_restWalk_of_concrete__b8d512f73158
-- name    : P2M_Formalism_MainNotions_G_LatticeSystems_restWalk_of_concrete__b8d512f73158
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:03:45.106478+00:00
-- url     : https://prove2.me/theorems/6841a4df-af3f-5dd9-b1e3-55982c9a544d
-- title:
--   P2 M Formalism Main Notions G Lattice Systems rest Walk of concrete  b8d512f73158: P2 M Formalism Main Notions G Lattice Systems rest Walk of concrete  b8d512f73158
-- statement:
--   The P2 M Formalism Main Notions G Lattice Systems rest Walk of concrete  b8d512f73158 construction uses the P2 M Formalism Main Notions G Lattice Systems rest Walk of concrete  b8d512f73158 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L897-L900
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L897-L900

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

theorem P2M_Formalism_MainNotions_G_LatticeSystems_restWalk_of_concrete__b8d512f73158 (G : GAtP p) (VV : Finset (Fin G.P.nV)) (t : Fin G.P.nV → ℕ) (Dd : ℕ)
    (κ : Fin G.P.nV → ℝ) (h1 : ∀ v ∈ VV, LocalLatticeChain G v (t v)) (h2 : RestNat G VV t)
    (h3 : RestJ G VV t Dd κ) : RestWalk G VV t Dd κ := by sorry

alias «Formalism».«MainNotions».«G».«LatticeSystems».«restWalk_of_concrete'» := P2M_Formalism_MainNotions_G_LatticeSystems_restWalk_of_concrete__b8d512f73158
