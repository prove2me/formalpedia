-- Prove2me | Theorems.hex_8e.hex_ec.Thm_Formalism_MainNotions_LeviCoordinates_cusp_facts_of_geometry
-- name    : Formalism.MainNotions.LeviCoordinates.cusp_facts_of_geometry
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:20:23.794614+00:00
-- url     : https://prove2.me/theorems/8eec819e-7291-5a81-af17-d1b044e3ef6c
-- title:
--   Levi Coordinates: cusp facts of geometry
-- statement:
--   The Levi Coordinates construction uses the cusp facts of geometry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/TheoremCountStatementOfGeometry.lean#L123-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/TheoremCountStatementOfGeometry.lean#L123-L137

import Definitions.hex_c0.hex_f4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnTwoPowMul
import Definitions.hex_ff.hex_dc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_DedekindResidueLeOfAdmitted
import Definitions.hex_f3.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDAll
import Definitions.hex_e3.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_NearCountOfLayers
import Definitions.hex_b1.hex_f5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_TheoremCountStatementOfGeometry
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.LeviCoordinates.cusp_facts_of_geometry : ∃ c₁ cb : ℝ, 0 < c₁ ∧ 0 < cb ∧ ∀ Cd Cq : ℝ, 1 ≤ Cd → 0 ≤ Cq → 16 * Cq ≤ Cd → ∃ C₁ : ℝ, 1 ≤ C₁ ∧
    ∀ Cv Cres A : ℝ, 1 ≤ Cv → 1 ≤ A → ∃ n₁ : ℕ, ∀ (n₀ : ℕ) (C cε : ℝ), n₁ ≤ n₀ → 0 < cε → cε ≤ 1 / 90000 →
      (∀ X : CData, cn_ResBound X Cres) →
      (StepsG n₀ A C cb cε Cv Cd Cq → StepsC' n₀ A C cb c₁ 1 cε C₁) ∧
      (StepsG'' n₀ A C cb cε Cv Cd Cq → StepsC'' n₀ A C cb c₁ 1 cε C₁) := by sorry
