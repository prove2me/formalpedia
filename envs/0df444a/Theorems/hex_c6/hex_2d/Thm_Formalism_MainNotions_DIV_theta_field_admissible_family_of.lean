-- Prove2me | Theorems.hex_c6.hex_2d.Thm_Formalism_MainNotions_DIV_theta_field_admissible_family_of
-- name    : Formalism.MainNotions.DIV.theta_field_admissible_family_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:54:02.272922+00:00
-- url     : https://prove2.me/theorems/c62dab02-b10b-5613-833c-ed67e4eb2838
-- title:
--   DIV: theta field admissible family of
-- statement:
--   The DIV construction uses the theta field admissible family of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean#L205-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean#L205-L213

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

theorem Formalism.MainNotions.DIV.theta_field_admissible_family_of (PF : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, ModuliIntegralCharts.Prov (Fm.D x i))
    (T : ∀ x (h1 : Fm.x1 < x) (i : Fm.Ix x), TieJet (Y.lo x h1 i) (PF x h1 i)) (ka CP AP Crr : ℝ) (hR : 2 ≤ Crr) (hC : 16 ≤ CP)
    (hA : 7 ≤ AP) (s66 : ModuliIntegralCharts.FamilyPacketImplication Fm PF ka) (a66 : ∀ x hx i, ModuliIntegralCharts.admitted (Fm.D x i) (PF x hx i))
    (hr : ∃ x0 : ℝ, ∀ x (h1 : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, FieldSizeClauses (Fm.L x i) (Y.lo x h1 i) CP AP Crr) :
    ∃ x0 : ℝ, ∀ x (h1 : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      sizeConstantAtParamsWeight.adm5 (Fm.D x i) (Fm.L x i) (Fm.X x i) (Y.fl x h1 i) (Y.lo x h1 i) CP AP Crr := by sorry
