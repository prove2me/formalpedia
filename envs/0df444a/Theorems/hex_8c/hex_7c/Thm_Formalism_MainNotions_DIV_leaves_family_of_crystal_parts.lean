-- Prove2me | Theorems.hex_8c.hex_7c.Thm_Formalism_MainNotions_DIV_leaves_family_of_crystal_parts
-- name    : Formalism.MainNotions.DIV.leaves_family_of_crystal_parts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:57:47.690555+00:00
-- url     : https://prove2.me/theorems/8c7c786f-893e-581f-9f09-22223343ab73
-- title:
--   DIV: leaves family of crystal parts
-- statement:
--   The DIV construction uses the leaves family of crystal parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean#L242-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean#L242-L260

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
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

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
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Y : sizeConstantAtParamsWeight.LocF Fm)
  (XF : IntegralModelsLocalData.ProvF Fm) (YF : BoundaryLocalData.ProvF Fm (fun x hx i => (XF x hx i).P))

theorem Formalism.MainNotions.DIV.leaves_family_of_crystal_parts (T : ∀ x (h1 : Fm.x1 < x) (i : Fm.Ix x), TieJet (Y.lo x h1 i) (XF x h1 i).P) (ka Ca Aa Ra : ℝ)
    (hR : 2 ≤ Ra) (hC : 16 ≤ Ca) (hA : 7 ≤ Aa)
    (sa : IntegralModelsLocalData.FamilyPacketImplication Fm XF) (sb : BoundaryLocalData.FamilyKeyFormulaOfAdmissible Fm (fun x hx i => (XF x hx i).P) YF ka)
    (a : IntegralModelsLocalData.AdmFx Fm XF) (lv : BoundaryLocalHypothesesAlongFamily Fm XF YF)
    (lf : ∃ x0 : ℝ, ∀ x (h1 : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      sizeConstantAtParamsWeight.adm3 (Fm.D x i) (Fm.X x i) (Y.fl x h1 i) (Y.lo x h1 i) ∧
      FieldSizeClauses (Fm.L x i) (Y.lo x h1 i) Ca Aa Ra ∧
      sizeConstantAtParamsWeight.adm6 (Fm.D x i) (Fm.X x i) (Y.fl x h1 i) (Y.lo x h1 i) ∧
      sizeConstantAtParamsWeight.adm9 (Fm.D x i) (Fm.L x i) (Fm.X x i) (Y.fl x h1 i) (Y.lo x h1 i) Ca Aa Ra) :
    ∃ x0 : ℝ, ∀ x (h1 : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      sizeConstantAtParamsWeight.adm3 (Fm.D x i) (Fm.X x i) (Y.fl x h1 i) (Y.lo x h1 i) ∧
      sizeConstantAtParamsWeight.adm5 (Fm.D x i) (Fm.L x i) (Fm.X x i) (Y.fl x h1 i) (Y.lo x h1 i) Ca Aa Ra ∧
      sizeConstantAtParamsWeight.adm6 (Fm.D x i) (Fm.X x i) (Y.fl x h1 i) (Y.lo x h1 i) ∧
      sizeConstantAtParamsWeight.adm9 (Fm.D x i) (Fm.L x i) (Fm.X x i) (Y.fl x h1 i) (Y.lo x h1 i) Ca Aa Ra := by sorry
