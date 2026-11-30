-- Prove2me | Theorems.hex_5a.hex_7c.Thm_Formalism_MainNotions_G_LatticeSystems_problem_of_lemma_J_everywhere
-- name    : Formalism.MainNotions.G.LatticeSystems.problem_of_lemma_J_everywhere
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:58:32.580572+00:00
-- url     : https://prove2.me/theorems/5a7c52f7-72eb-5f22-b473-0083d701a778
-- title:
--   Lattice Systems: problem of lemma J everywhere
-- statement:
--   The Lattice Systems construction uses the problem of lemma J everywhere property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L4440-L4443
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L4440-L4443

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas

theorem Formalism.MainNotions.G.LatticeSystems.problem_of_lemma_J_everywhere (D : Formalism.BasicNotions.D7)
    (h : ∀ (u : D.what₂.Word) (w : D.what₂.places.Pl)
      (hh : Formalism.BasicNotions.GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)), RestJAll (D.gat u w hh)) : IntegralityFromMetric D := by sorry
