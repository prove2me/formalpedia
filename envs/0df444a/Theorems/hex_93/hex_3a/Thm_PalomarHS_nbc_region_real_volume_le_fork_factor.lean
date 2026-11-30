-- Prove2me | Theorems.hex_93.hex_3a.Thm_PalomarHS_nbc_region_real_volume_le_fork_factor
-- name    : PalomarHS.nbc_region_real_volume_le_fork_factor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:54:40.408986+00:00
-- url     : https://prove2.me/theorems/933a36f3-3325-5a2d-9be2-4c554bd2b0df
-- title:
--   Palomar HS: nbc region real volume le fork factor
-- statement:
--   The Palomar HS construction uses the nbc region real volume le fork factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/Solution.lean#L97-L103
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/Solution.lean#L97-L103

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Definitions.hex_f1.hex_44.Def_PalomarHS_Solution
set_option autoImplicit true
open PalomarHS
open HsVirial
open MeasureTheory

theorem PalomarHS.nbc_region_real_volume_le_fork_factor
    {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    hardSphereNBCVolume (k := k) (d := 3) T ≤
      (17 / 32 : ℝ) ^ hardSphereNu T * hardSphereKappa ^ (k - 1) := by sorry
