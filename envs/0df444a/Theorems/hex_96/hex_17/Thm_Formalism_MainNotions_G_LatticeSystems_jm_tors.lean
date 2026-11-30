-- Prove2me | Theorems.hex_96.hex_17.Thm_Formalism_MainNotions_G_LatticeSystems_jm_tors
-- name    : Formalism.MainNotions.G.LatticeSystems.jm_tors
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:48:19.083275+00:00
-- url     : https://prove2.me/theorems/961738be-0396-529a-aa54-f95612053ac7
-- title:
--   Lattice Systems: jm tors
-- statement:
--   The Lattice Systems construction uses the jm tors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3555-L3558
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3555-L3558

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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.GradedWeylDivisibility
variable {O Kf V : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [IsFractionRing O Kf] [AddCommGroup V] [Module Kf V] [Module O V] [IsScalarTower O Kf V]
include Kf
omit [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.G.LatticeSystems.jm_tors (c : O) (hc : c ≠ 0) (x : V) (h : c • x = 0) : x = 0 := by sorry
