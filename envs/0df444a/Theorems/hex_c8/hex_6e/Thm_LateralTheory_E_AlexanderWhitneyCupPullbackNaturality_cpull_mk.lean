-- Prove2me | Theorems.hex_c8.hex_6e.Thm_LateralTheory_E_AlexanderWhitneyCupPullbackNaturality_cpull_mk
-- name    : LateralTheory.E.AlexanderWhitneyCupPullbackNaturality.cpull_mk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:46:18.663445+00:00
-- url     : https://prove2.me/theorems/c86e4880-c59e-5f7e-a8b4-9da0b8681cee
-- title:
--   Alexander Whitney Cup Pullback Naturality: cpull mk
-- statement:
--   The Alexander Whitney Cup Pullback Naturality construction uses the cpull mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IsChernClassCocycle.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IsChernClassCocycle.lean#L13-L14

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

theorem LateralTheory.E.AlexanderWhitneyCupPullbackNaturality.cpull_mk {R : Type} [CommRing R] {E E' : Spc} (f : E ⟶ E') (I : Cx R) {n : ℤ} (α : Cocycle ((chains R).obj E') I n) :
    cpull ((chains R).map f) I n (CohomologyClass.mk α) = CohomologyClass.mk (pcoc f α) := by sorry
