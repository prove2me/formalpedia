-- Prove2me | Theorems.hex_4d.hex_82.Thm_PalomarHS_nbc_region_real_volume_le_kappa
-- name    : PalomarHS.nbc_region_real_volume_le_kappa
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:54:39.145577+00:00
-- url     : https://prove2.me/theorems/4d820bdf-f368-5bd6-a26a-16b09b209592
-- title:
--   Palomar HS: nbc region real volume le kappa
-- statement:
--   The Palomar HS construction uses the nbc region real volume le kappa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/Solution.lean#L87-L95
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/Solution.lean#L87-L95

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Definitions.hex_f1.hex_44.Def_PalomarHS_Solution
set_option autoImplicit true
open PalomarHS
open HsVirial
open MeasureTheory

theorem PalomarHS.nbc_region_real_volume_le_kappa
    {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    (volume : Measure (HardSphereConfiguration k 3)).real
        (nbcRegion (V := Fin k)
          (hardSphereActiveExact (k := k) (d := 3)) T) ≤
      hardSphereKappa ^ (k - 1) := by sorry
