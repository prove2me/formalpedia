-- Prove2me | Theorems.hex_85.hex_8a.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_freeK
-- name    : Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.freeK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:44:56.671171+00:00
-- url     : https://prove2.me/theorems/858a6906-4cb9-4a1d-a003-0db46a0f26b2
-- title:
--   Torsion Bound Cyclotomic: free K
-- statement:
--   The Torsion Bound Cyclotomic construction uses the free K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/FrobeniusPowerCongruenceHolds.lean#L62-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/FrobeniusPowerCongruenceHolds.lean#L62-L70

import Definitions.hex_a0.hex_15.Def_Formalism_WachLatticeTwists_HodgeTateChains_FrobeniusPowerCongruence
import Definitions.hex_ee.hex_ac.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_H2KilledByTateDuality
import Definitions.hex_c5.hex_42.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_FiltPow
import Definitions.hex_f4.hex_4e.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_FrobeniusPowerCongruenceHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic

theorem Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.freeK : StatFreeK := by sorry
