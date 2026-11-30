-- Prove2me | Theorems.hex_69.hex_f2.Thm_Formalism_MainNotions_OrbitPlaces_kernelValuation_of_twisted
-- name    : Formalism.MainNotions.OrbitPlaces.kernelValuation_of_twisted
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:33:02.109336+00:00
-- url     : https://prove2.me/theorems/69f22be4-113f-5f84-ab6f-2c3e14cc05ce
-- title:
--   Orbit Places: kernel Valuation of twisted
-- statement:
--   The Orbit Places construction uses the kernel Valuation of twisted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L1605-L1614
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L1605-L1614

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
variable {Dx : DivX D} {T : TwForms D}

theorem Formalism.MainNotions.OrbitPlaces.kernelValuation_of_twisted (T : TwForms D) (u : D.what₂.Word) (w : D.what₂.places.Pl) {i : ℕ} (hi : i < D.R.m) {s : ℝ}
    (h : KGeTw T u D.what₂.mu0 w i s) : KGe0 D u w i s := by sorry
