-- Prove2me | Theorems.hex_68.hex_52.Thm_GlobalTheory_CovHt_FrameCmp_sum_abs_exOf_le
-- name    : GlobalTheory.CovHt.FrameCmp.sum_abs_exOf_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:49:23.895691+00:00
-- url     : https://prove2.me/theorems/6852ec40-4cda-5e3c-ac8e-4d79d0b609b6
-- title:
--   Frame Cmp: sum abs ex Of le
-- statement:
--   The Frame Cmp construction uses the sum abs ex Of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumAbsExOfLe.lean#L224-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumAbsExOfLe.lean#L224-L258

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_c9.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHTFrameCpAndNonempty
import Definitions.hex_34.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagNeZeroOfLinearIndependent
import Definitions.hex_6c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateInclusionRaynaudExtensionAlgebraicPoint
import Definitions.hex_6a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMapToModel
import Definitions.hex_da.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilCharSurjectiveAndMapRangeAl
import Definitions.hex_01.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GradedDifferentComparison
import Definitions.hex_7c.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_PadicValNatAbsNormEqZero
import Definitions.hex_18.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumAbsExOfLe
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovHt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.FrameCmp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.CovHt.FrameCmp.sum_abs_exOf_le (u : AllWt.Weight Dw) :
    ∑ s : (Σ τ : E →+* ℂ, Fin (Dw.mult τ)), |(exOf Dw u 0 (some s) : ℝ)| ≤ l1 u := by sorry
