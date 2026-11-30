-- Prove2me | Theorems.hex_b0.hex_2e.Thm_LateralTheory_E_AlexanderWhitneyCupPullbackNaturality_isAW_pull
-- name    : LateralTheory.E.AlexanderWhitneyCupPullbackNaturality.isAW_pull
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:46:56.652362+00:00
-- url     : https://prove2.me/theorems/b02e752e-bf83-5f84-b191-8b83634f7905
-- title:
--   Alexander Whitney Cup Pullback Naturality: is AW pull
-- statement:
--   The Alexander Whitney Cup Pullback Naturality construction uses the is AW pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IsChernClassCocycle.lean#L86-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IsChernClassCocycle.lean#L86-L92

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

theorem LateralTheory.E.AlexanderWhitneyCupPullbackNaturality.isAW_pull {R : Type} [CommRing R] {I J K : Cx R} (μ : Pair I J K) {E E' : Spc} (f : E ⟶ E') {n m k : ℤ}
    (hk : n + m = k) {α : Cocycle ((chains R).obj E') I n} {β : Cocycle ((chains R).obj E') J m}
    {γ : Cocycle ((chains R).obj E') K k} (h : μ.IsAW hk α.1 β.1 γ.1) :
    μ.IsAW hk (pcoc f α).1 (pcoc f β).1 (pcoc f γ).1 := by sorry
