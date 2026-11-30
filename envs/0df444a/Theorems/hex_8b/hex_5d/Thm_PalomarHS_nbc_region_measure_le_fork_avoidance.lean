-- Prove2me | Theorems.hex_8b.hex_5d.Thm_PalomarHS_nbc_region_measure_le_fork_avoidance
-- name    : PalomarHS.nbc_region_measure_le_fork_avoidance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:54:33.257799+00:00
-- url     : https://prove2.me/theorems/8b5dbbb2-d83d-4f53-bac2-e02721f577d4
-- title:
--   Palomar HS: nbc region measure le fork avoidance
-- statement:
--   The Palomar HS construction uses the nbc region measure le fork avoidance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/Solution.lean#L58-L67
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/Solution.lean#L58-L67

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Definitions.hex_f1.hex_44.Def_PalomarHS_Solution
set_option autoImplicit true
open PalomarHS
open HsVirial
open MeasureTheory

theorem PalomarHS.nbc_region_measure_le_fork_avoidance
    {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hP : hardSphereForkPacking T P) :
    (volume : Measure (HardSphereConfiguration k 3))
        (nbcRegion (V := Fin k)
          (hardSphereActiveExact (k := k) (d := 3)) T) ≤
      volume (hardSphereForkAvoidanceRegion T P) := by sorry
