-- Prove2me | Theorems.hex_5c.hex_93.Thm_P2M_GlobalTheory_PolDeg_TautBaseModel_val____zero_92be1568c965
-- name    : P2M_GlobalTheory_PolDeg_TautBaseModel_val____zero_92be1568c965
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:41:53.851427+00:00
-- url     : https://prove2.me/theorems/5c93e312-29f8-550b-b2b5-bd75183d780b
-- title:
--   P2 M Global Theory Pol Deg Taut Base Model val    zero 92be1568c965: P2 M Global Theory Pol Deg Taut Base Model val    zero 92be1568c965
-- statement:
--   The P2 M Global Theory Pol Deg Taut Base Model val    zero 92be1568c965 construction uses the P2 M Global Theory Pol Deg Taut Base Model val    zero 92be1568c965 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotExistsDataOfNotSymm.lean#L87-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotExistsDataOfNotSymm.lean#L87-L92

import Mathlib
import Definitions.hex_43.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsOfPoint
import Definitions.hex_28.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTauLattice
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_06.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerFactor
import Definitions.hex_f6.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotExistsDataOfNotSymm
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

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

theorem P2M_GlobalTheory_PolDeg_TautBaseModel_val____zero_92be1568c965 (a : Fin T.r → ℤ) (z J) (hJ : Good T.M.L z J) : val (T.τ₀ 0 a) (𝟙 _) z J = 1 := by sorry

alias «GlobalTheory».«PolDeg».«TautBaseModel».«val_τ₀_zero» := P2M_GlobalTheory_PolDeg_TautBaseModel_val____zero_92be1568c965
