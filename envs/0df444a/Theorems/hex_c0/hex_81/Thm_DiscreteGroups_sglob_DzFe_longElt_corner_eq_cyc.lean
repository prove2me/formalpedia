-- Prove2me | Theorems.hex_c0.hex_81.Thm_DiscreteGroups_sglob_DzFe_longElt_corner_eq_cyc
-- name    : DiscreteGroups.sglob.DzFe.longElt_corner_eq_cyc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:37:03.618465+00:00
-- url     : https://prove2.me/theorems/c081b9f2-8551-5853-8a6c-7e218f1e6ffc
-- title:
--   Dz Fe: long Elt corner eq cyc
-- statement:
--   The Dz Fe construction uses the long Elt corner eq cyc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LongEltCornerEqCyc.lean#L12-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LongEltCornerEqCyc.lean#L12-L62

import Mathlib
import Definitions.hex_f9.hex_57.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeCyc
import Definitions.hex_89.hex_17.Def_Development_DiscreteGroups_GlobalIrreducibility_LongEltCornerEqCyc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ}

theorem DiscreteGroups.sglob.DzFe.longElt_corner_eq_cyc (m : ℕ) :
    longElt (m + 1) (ZMod g) * corner (longElt m (ZMod g)) = cyc g (m + 1) := by sorry
