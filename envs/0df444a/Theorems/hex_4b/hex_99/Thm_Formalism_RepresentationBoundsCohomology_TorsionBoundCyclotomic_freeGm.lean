-- Prove2me | Theorems.hex_4b.hex_99.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_freeGm
-- name    : Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.freeGm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:10:04.333475+00:00
-- url     : https://prove2.me/theorems/4b998c63-73a3-5162-95b1-1a381388a0f9
-- title:
--   Torsion Bound Cyclotomic: free Gm
-- statement:
--   The Torsion Bound Cyclotomic construction uses the free Gm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/H2KilledByTateDuality.lean#L170-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/H2KilledByTateDuality.lean#L170-L182

import Definitions.hex_e3.hex_99.Def_Formalism_WachLatticeTwists_HodgeTateChains_H2KilledByTateDuality
import Definitions.hex_0f.hex_45.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_TwistKill
import Definitions.hex_ee.hex_ac.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_H2KilledByTateDuality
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
open Polynomial

theorem Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.freeGm : StatFreeGm := by sorry
