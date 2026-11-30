-- Prove2me | Theorems.hex_9e.hex_cd.Thm_Formalism_MainNotions_OrbitPlaces_classSum
-- name    : Formalism.MainNotions.OrbitPlaces.classSum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:32:55.277138+00:00
-- url     : https://prove2.me/theorems/9ecd013b-cf4c-5bf9-9480-9bc932cfda5e
-- title:
--   Orbit Places: class Sum
-- statement:
--   The Orbit Places construction uses the class Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L578-L655
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L578-L655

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
variable {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {w : D.what₂.places.Pl}

theorem Formalism.MainNotions.OrbitPlaces.classSum (V : ValLat M w) {i : ℕ} (hi : i < D.R.m) {s : ℝ} {n : ℕ} (hn : n ≠ 0)
    (hdiv : ∀ c, Nat.card (C.stab i c) ∣ n) (hF : ∀ φ ∈ M.Fi i, C.K i φ ∈ M.Fi (i + 1)) (hP : PairGe V i s) :
    KG M w i (s - (padicValNat (D.what₂.places.resChar w) n : ℝ)) := by sorry
