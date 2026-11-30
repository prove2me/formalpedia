-- Prove2me | Theorems.hex_cf.hex_22.Thm_Formalism_MainNotions_G_LatticeSystems_local_lattice_chain_of_local
-- name    : Formalism.MainNotions.G.LatticeSystems.local_lattice_chain_of_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:24:49.014601+00:00
-- url     : https://prove2.me/theorems/cf222ba8-74a1-40b1-8b47-2aa9d41fb1ac
-- title:
--   Lattice Systems: local lattice chain of local
-- statement:
--   The Lattice Systems construction uses the local lattice chain of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L914-L929
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L914-L929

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

theorem Formalism.MainNotions.G.LatticeSystems.local_lattice_chain_of_local (G : GAtP p) (v : Fin G.P.nV) (tv : ℕ) (h : RestLocD G v) : LocalLatticeChain G v tv := by sorry
