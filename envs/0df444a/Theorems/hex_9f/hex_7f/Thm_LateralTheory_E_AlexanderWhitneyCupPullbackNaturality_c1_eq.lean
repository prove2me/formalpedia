-- Prove2me | Theorems.hex_9f.hex_7f.Thm_LateralTheory_E_AlexanderWhitneyCupPullbackNaturality_c1_eq
-- name    : LateralTheory.E.AlexanderWhitneyCupPullbackNaturality.c1_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:46:15.734135+00:00
-- url     : https://prove2.me/theorems/9f7f6e2d-9fc6-563b-8589-55fbbc6da661
-- title:
--   Alexander Whitney Cup Pullback Naturality: c1 eq
-- statement:
--   The Alexander Whitney Cup Pullback Naturality construction uses the c1 eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IsChernClassCocycle.lean#L117-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IsChernClassCocycle.lean#L117-L124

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

theorem LateralTheory.E.AlexanderWhitneyCupPullbackNaturality.c1_eq (hX : ChernClassExists) (hU : ChernClassUnique) {q : ℕ} [NeZero q] {E : Spc} (L : E ⟶ ofCat (glCat 1)) (h : Inv q E)
    (γ : Cocycle ((chains (ZMod q)).obj E) (res _ (tw q 1)) 2) (hγ : IsChernClassCocycle q L γ) : c1 q L = CohomologyClass.mk γ := by sorry
