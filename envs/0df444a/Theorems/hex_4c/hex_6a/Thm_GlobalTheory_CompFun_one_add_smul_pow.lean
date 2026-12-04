-- Prove2me | Theorems.hex_4c.hex_6a.Thm_GlobalTheory_CompFun_one_add_smul_pow
-- name    : GlobalTheory.CompFun.one_add_smul_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:19:03.604746+00:00
-- url     : https://prove2.me/theorems/4c6a21c0-83a7-581d-b5ca-a2135afe5043
-- title:
--   Comp Fun: one add smul pow
-- statement:
--   The Comp Fun construction uses the one add smul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsWeightZeroSectionOfPeriodSpaceFunction.lean#L211-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsWeightZeroSectionOfPeriodSpaceFunction.lean#L211-L218

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_7a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIdempotentSectionFamily
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Definitions.hex_b2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsWeightZeroSectionOfPeriodSpaceFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompFun
open GlobalTheory.CompIdem
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
  {l : Level H} {Xo : Moduli D l} {c : Coeff l}

theorem GlobalTheory.CompFun.one_add_smul_pow {K R : Type} [CommRing K] [CommRing R] [Algebra K R] {e : R} (he : e * e = e) (v : K)
    (m : ℕ) : (1 + (v - 1) • e) ^ m = 1 + (v ^ m - 1) • e := by sorry
