-- Prove2me | Theorems.hex_8d.hex_89.Thm_LateralTheory_E_AlexanderWhitneyCupPullbackNaturality_cup_nat
-- name    : LateralTheory.E.AlexanderWhitneyCupPullbackNaturality.cup_nat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:46:12.792707+00:00
-- url     : https://prove2.me/theorems/8d89a0cb-d434-5634-bc61-3ab8e1d2be42
-- title:
--   Alexander Whitney Cup Pullback Naturality: cup nat
-- statement:
--   The Alexander Whitney Cup Pullback Naturality construction uses the cup nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IsChernClassCocycle.lean#L94-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IsChernClassCocycle.lean#L94-L106

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_6d.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_IsChernClassCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.AlexanderWhitneyCupPullbackNaturality
variable (hE : LeafEvPull)
include hE

theorem LateralTheory.E.AlexanderWhitneyCupPullbackNaturality.cup_nat (hA : LeafCupAW) (hS : LeafCupSpec) {R : Type} [CommRing R] {I J K : Cx R} (μ : Pair I J K) {E E' : Spc}
    (f : E ⟶ E') {n m k : ℤ} (hk : n + m = k) (a : CohomologyClass ((chains R).obj E') I n)
    (b : CohomologyClass ((chains R).obj E') J m) :
    cpull ((chains R).map f) K k (μ.cup E' hk a b) =
      μ.cup E hk (cpull ((chains R).map f) I n a) (cpull ((chains R).map f) J m b) := by sorry
