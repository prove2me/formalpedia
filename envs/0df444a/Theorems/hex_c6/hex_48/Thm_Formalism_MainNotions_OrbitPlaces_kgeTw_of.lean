-- Prove2me | Theorems.hex_c6.hex_48.Thm_Formalism_MainNotions_OrbitPlaces_kgeTw_of
-- name    : Formalism.MainNotions.OrbitPlaces.kgeTw_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:33:04.720237+00:00
-- url     : https://prove2.me/theorems/c64850f1-4388-5983-85c6-6ba5fa90c2fe
-- title:
--   Orbit Places: kge Tw of
-- statement:
--   The Orbit Places construction uses the kge Tw of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L1464-L1585
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L1464-L1585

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

theorem Formalism.MainNotions.OrbitPlaces.kgeTw_of (E : KerEnt D Dx T) (hU : E.UnUnit) (hR : KmapRat E) {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl}
    (hUs : DV.Used D μ) (hL : LevFree Dx u μ w) {i : ℕ} (hi : i < D.R.m) {B : ℝ} (hE : EntK E u μ w i B) {n : ℕ} (hn : n ≠ 0)
    (hdiv : ∀ c, Nat.card ((D.chTw u μ).stab i c) ∣ n)
    (hF : ∀ φ ∈ (T.fm u μ).Fi i, (D.chTw u μ).K i φ ∈ (T.fm u μ).Fi (i + 1)) :
    KGeTw T u μ w i (B - (padicValNat (D.what₂.places.resChar w) n : ℝ)) := by sorry
