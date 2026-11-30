-- Prove2me | Theorems.hex_a9.hex_6f.Thm_LateralTheory_E_AlexanderWhitneyCupPullbackNaturality_inv_pull
-- name    : LateralTheory.E.AlexanderWhitneyCupPullbackNaturality.inv_pull
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:46:18.296124+00:00
-- url     : https://prove2.me/theorems/a96f1489-90ed-5fb6-84ac-86aa2ea18597
-- title:
--   Alexander Whitney Cup Pullback Naturality: inv pull
-- statement:
--   The Alexander Whitney Cup Pullback Naturality construction uses the inv pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IsChernClassCocycle.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IsChernClassCocycle.lean#L24-L25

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

theorem LateralTheory.E.AlexanderWhitneyCupPullbackNaturality.inv_pull {q : ℕ} {E E' : Spc} (f : E ⟶ E') (h : Inv q E') : Inv q E := by sorry
