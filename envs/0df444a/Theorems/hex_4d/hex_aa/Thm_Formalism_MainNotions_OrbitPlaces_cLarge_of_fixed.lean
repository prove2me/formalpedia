-- Prove2me | Theorems.hex_4d.hex_aa.Thm_Formalism_MainNotions_OrbitPlaces_cLarge_of_fixed
-- name    : Formalism.MainNotions.OrbitPlaces.cLarge_of_fixed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:33:05.532716+00:00
-- url     : https://prove2.me/theorems/4daa4b1d-83dd-597e-a36f-b16f81903007
-- title:
--   Orbit Places: c Large of fixed
-- statement:
--   The Orbit Places construction uses the c Large of fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L287-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L287-L289

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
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
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable {D : D7}
variable {L : SizeData₂ D}

theorem Formalism.MainNotions.OrbitPlaces.cLarge_of_fixed {K : Consts} {ce : ErrC} (h6 : ce.c6 = 12) (hd : ce.dig = 3) (h1 : K.dl1 = 5) (h2 : 0 ≤ K.dl2) :
    CLarge 11 1 K ce := by sorry
