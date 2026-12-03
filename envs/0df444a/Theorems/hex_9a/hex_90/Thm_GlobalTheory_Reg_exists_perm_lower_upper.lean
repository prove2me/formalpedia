-- Prove2me | Theorems.hex_9a.hex_90.Thm_GlobalTheory_Reg_exists_perm_lower_upper
-- name    : GlobalTheory.Reg.exists_perm_lower_upper
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:15:35.138187+00:00
-- url     : https://prove2.me/theorems/9a90f208-11ff-5dc4-b600-fa898ac71b03
-- title:
--   Reg: exists perm lower upper
-- statement:
--   The Reg construction uses the exists perm lower upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/FlagChartsCoverFramedFieldPoints.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/FlagChartsCoverFramedFieldPoints.lean#L19-L26

import Mathlib
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_a9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFlagCellChartOverFramedAffineOpenStatement
import Definitions.hex_71.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIntegralSmoothChartFrameModuliStatement
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsTriangularReframeExistsAndUniqueStatement
import Definitions.hex_94.hex_18.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIntegralPivotDecomposition
import Definitions.hex_85.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FlagChartsCoverFramedFieldPoints
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Reg
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg

theorem GlobalTheory.Reg.exists_perm_lower_upper {L : Type} [Field L] {n : ℕ} (g : Matrix (Fin n) (Fin n) L) (hg : IsUnit g.det) :
    ∃ (σ : Equiv.Perm (Fin n)) (u b : Matrix (Fin n) (Fin n) L),
      (∀ i j : Fin n, i < j → u (σ i) j = 0) ∧ (∀ i, u (σ i) i = 1) ∧
      (b.BlockTriangular id ∧ ∀ i, b i i ≠ 0) ∧ g = u * b := by sorry
