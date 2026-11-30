-- Prove2me | Theorems.hex_4d.hex_2e.Thm_PalomarHS_close_pair_real_volume
-- name    : PalomarHS.close_pair_real_volume
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:54:44.396903+00:00
-- url     : https://prove2.me/theorems/4d2e79fa-8b24-5d0d-944f-3d5469db6276
-- title:
--   Palomar HS: close pair real volume
-- statement:
--   The Palomar HS construction uses the close pair real volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/Solution.lean#L105-L109
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/Solution.lean#L105-L109

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Definitions.hex_f1.hex_44.Def_PalomarHS_Solution
set_option autoImplicit true
open PalomarHS
open HsVirial
open MeasureTheory

theorem PalomarHS.close_pair_real_volume :
    (volume : Measure (HSPosition 3 × HSPosition 3)).real
        hardSphereClosePairRegion =
      5 * Real.pi ^ 2 / 6 := by sorry
