-- Prove2me | Theorems.hex_7e.hex_4a.Thm_GlobalTheory_PolDeg_TautBaseModel_exists_good_choice
-- name    : GlobalTheory.PolDeg.TautBaseModel.exists_good_choice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:37:50.416118+00:00
-- url     : https://prove2.me/theorems/7e4a0c01-04b3-51de-88e8-c53e11dfa300
-- title:
--   Taut Base Model: exists good choice
-- statement:
--   The Taut Base Model construction uses the exists good choice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotExistsDataOfNotSymm.lean#L101-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotExistsDataOfNotSymm.lean#L101-L103

import Mathlib
import Definitions.hex_43.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsOfPoint
import Definitions.hex_28.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTauLattice
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_06.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerFactor
import Definitions.hex_f6.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotExistsDataOfNotSymm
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
variable {o W : Type} [CommRing o] [CommRing W] [IsLocalRing W] (T : TautBase o W)

theorem GlobalTheory.PolDeg.TautBaseModel.exists_good_choice : ∃ (z : (𝟙_ (Over (Sp W))).left) (J : _), Good T.M.L z J := by sorry
