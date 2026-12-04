-- Prove2me | Theorems.hex_c7.hex_77.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_card_band
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.card_band
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:58:54.433475+00:00
-- url     : https://prove2.me/theorems/c7775b1b-f889-53e9-9cbe-9c44012b6633
-- title:
--   Genus Mass Volumes: card band
-- statement:
--   The Genus Mass Volumes construction uses the card band property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PNamed.lean#L100-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PNamed.lean#L100-L102

import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_1a.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CardinalityOfBand
import Definitions.hex_03.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PNamed
import Theorems.hex_20.hex_8e.Thm_UpperTheory_Reformulated_B_CardinalityOfBand_card_band

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.card_band (m a b : ℕ) (hb : b ≤ m) :
    (Finset.univ.filter (fun i : Fin m => band m a b i = true)).card = b - a := by sorry
