-- Prove2me | Theorems.hex_d3.hex_a0.Thm_Formalism_MainNotions_DIV_size_parameter_bounds_family_of
-- name    : Formalism.MainNotions.DIV.size_parameter_bounds_family_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:53:48.969168+00:00
-- url     : https://prove2.me/theorems/d3a064dc-e44e-5330-933f-19c9a43681c0
-- title:
--   DIV: size parameter bounds family of
-- statement:
--   The DIV construction uses the size parameter bounds family of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean#L1014-L1048
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean#L1014-L1048

import Mathlib
import Definitions.hex_d5.hex_36.Def_Formalism_SharpRestriction_Divisibility_FlipOneTwo
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_81.hex_71.Def_Formalism_GelfandTransference_HadamardGelfand_Transference
import Definitions.hex_28.hex_80.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_LogDiscriminantLeSquareSizeFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions

theorem Formalism.MainNotions.DIV.size_parameter_bounds_family_of {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (CP AP Cq : ℝ) (hCP : 0 ≤ CP)
    (hPP : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), placeRankTwoOne.PP (Fm.D x i) (Fm.L x i) CP AP ≤ (Fm.parT x hx i).PP) (hCq : Cq ≤ 2 * Fm.Ct + 5) (hCb : Fm.Ct ≤ Fm.Cb)
    (x : ℝ) (hx : Fm.x1 < x) (i : Fm.Ix x) :
    (4 * placeRankTwoOne.TT (Fm.D x i) (Fm.L x i) CP AP ^ 2 ≤ LevelStarExponents.h0 (Fm.L x i) ∧
    placeRankTwoOne.PP (Fm.D x i) (Fm.L x i) CP AP * placeRankTwoOne.TT (Fm.D x i) (Fm.L x i) CP AP * ((Fm.D x i).R.r : ℝ) *
      ((Fm.D x i).R.f : ℝ) ^ 2 * ((Fm.D x i).R.m : ℝ) ^ 2 * (Fm.D x i).R.k * placeRankTwoOne.dimY (Fm.D x i)
      ≤ LevelStarExponents.h0 (Fm.L x i) ∧
    placeRankTwoOne.PP (Fm.D x i) (Fm.L x i) CP AP ^ 2 * ((Fm.D x i).R.r : ℝ) * (Fm.D x i).R.m * (Fm.D x i).R.k *
      (placeRankTwoOne.dimY (Fm.D x i) : ℝ) ^ 3 ≤ (Fm.L x i).sc.b ∧
    placeRankTwoOne.PP (Fm.D x i) (Fm.L x i) CP AP * placeRankTwoOne.TT (Fm.D x i) (Fm.L x i) CP AP *
      (placeRankTwoOne.dimY (Fm.D x i) : ℝ) ^ 2 * Real.log (Fm.L x i).sc.b ≤ (Fm.L x i).sc.b ∧
    placeRankTwoOne.PP (Fm.D x i) (Fm.L x i) CP AP * Real.sqrt (Fm.L x i).sc.b ≤ (Fm.L x i).sc.b) ∧
    (|(Fm.L x i).logDerivativeAtOne| ≤ (Fm.L x i).sc.x ^ (Fm.L x i).sc.eps ∧
    (Fm.L x i).sc.x ^ Cq < ((Fm.D x i).host.q : ℝ) ∧ (Fm.L x i).sc.x ^ Cq < ((Fm.D x i).host.d : ℝ) ∧
    Real.log (Fm.D x i).host.q ≤ (Fm.L x i).sc.x ^ ((Fm.L x i).sc.eps / 4) ∧
    Real.log (Fm.D x i).host.d ≤ (Fm.L x i).sc.x ^ ((Fm.L x i).sc.eps / 4) ∧
    (∀ l, (Fm.D x i).host.g l % LevelStarExponents.condE (Fm.D x i) = 1 ∧
      (((Fm.D x i).R.k : ℝ) * (Fm.L x i).sc.b) ^ 8 ≤ ((Fm.D x i).host.g l : ℝ) ∧
      Real.log ((Fm.D x i).host.g l) ≤ (Fm.CYL + 1) * (Fm.L x i).sc.L)) := by sorry
