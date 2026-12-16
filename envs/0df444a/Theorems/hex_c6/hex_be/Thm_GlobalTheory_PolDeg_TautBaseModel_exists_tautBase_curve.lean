-- Prove2me | Theorems.hex_c6.hex_be.Thm_GlobalTheory_PolDeg_TautBaseModel_exists_tautBase_curve
-- name    : GlobalTheory.PolDeg.TautBaseModel.exists_tautBase_curve
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:14:22.181844+00:00
-- url     : https://prove2.me/theorems/c6bee6f4-0041-5341-9185-d283ff718287
-- title:
--   Taut Base Model: exists taut Base curve
-- statement:
--   The Taut Base Model construction uses the exists taut Base curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotExistsDataOfNotSymm.lean#L38-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotExistsDataOfNotSymm.lean#L38-L68

import Mathlib
import Definitions.hex_43.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsOfPoint
import Definitions.hex_28.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTauLattice
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_06.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerFactor
import Definitions.hex_f6.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotExistsDataOfNotSymm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PolDeg GlobalTheory.PolDeg.TautBaseModel

theorem GlobalTheory.PolDeg.TautBaseModel.exists_tautBase_curve {o W : Type} [CommRing o] [CommRing W] [IsLocalRing W] [IsNoetherianRing W] (b : o →+* W)
    (h37 : IsUnit (37 : W)) : ∃ T : TautBase o W, T.b = b ∧ T.g = 1 ∧ T.r = 1 ∧ (∀ t : T.M.L.Gen, ¬ t.IsGen) ∧
    ∃ a, T.c₀ a ≠ 1 := by sorry
