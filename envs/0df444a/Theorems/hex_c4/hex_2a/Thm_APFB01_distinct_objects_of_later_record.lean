-- Prove2me | Theorems.hex_c4.hex_2a.Thm_APFB01_distinct_objects_of_later_record
-- name    : APFB01.distinct_objects_of_later_record
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-14T05:53:10.476463+00:00
-- url     : https://prove2.me/theorems/c42a4ea1-ce3c-4283-8c6f-e2b409a61990
-- title:
--   Distinct objects of later record
-- statement:
--   For a readout on the original states, suppose each proposition that it takes a specified value descends to the B01 quotient for the same continuation profile. Two states with different readout values then represent different physical classes.
-- source:
--   Sib v44 Theorems/Thm_APFB01_reversal_and_the_rate.lean:67

import Definitions.hex_46.hex_88.Def_APF_B01_DeclaredInput

set_option autoImplicit false

universe uX uP uR uS

namespace APFPaper5.K3
end APFPaper5.K3
open APFPaper5.K3

theorem APFB01.distinct_objects_of_later_record {X : Type uX} {Process : Type uP} {R : Type uR}
    (profile : X → Process → Prop) (later : X → R)
    (hfact : ∀ r : R, APFB01.Descends profile (fun x => later x = r)) (x y : X)
    (hne : later x ≠ later y) :
    APFB01.physicalClass profile x ≠ APFB01.physicalClass profile y := by sorry
