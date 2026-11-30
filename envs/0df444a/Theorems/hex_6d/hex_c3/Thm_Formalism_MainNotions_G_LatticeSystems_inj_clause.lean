-- Prove2me | Theorems.hex_6d.hex_c3.Thm_Formalism_MainNotions_G_LatticeSystems_inj_clause
-- name    : Formalism.MainNotions.G.LatticeSystems.inj_clause
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:37:35.024982+00:00
-- url     : https://prove2.me/theorems/6dc35ee7-e6db-4679-8bf6-cb0a15a69096
-- title:
--   Lattice Systems: inj clause
-- statement:
--   The Lattice Systems construction uses the inj clause property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L35-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L35-L48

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

theorem Formalism.MainNotions.G.LatticeSystems.inj_clause {O X : Type} [CommRing O] [AddCommGroup X] [Module O X]
    (Nst M M' : Submodule O X) (h : M' ≤ M) :
    Function.Injective (Submodule.mapQ (Submodule.comap M'.subtype Nst) (Submodule.comap M.subtype Nst)
      (Submodule.inclusion h) (fun _ hx => hx)) := by sorry
