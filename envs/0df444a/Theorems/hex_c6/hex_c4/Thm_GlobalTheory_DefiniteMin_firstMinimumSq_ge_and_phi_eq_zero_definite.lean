-- Prove2me | Theorems.hex_c6.hex_c4.Thm_GlobalTheory_DefiniteMin_firstMinimumSq_ge_and_phi_eq_zero_definite
-- name    : GlobalTheory.DefiniteMin.firstMinimumSq_ge_and_phi_eq_zero_definite
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:17:51.482618+00:00
-- url     : https://prove2.me/theorems/c6c4b1e6-c22f-5f2c-8182-e412ae9fa21d
-- title:
--   Definite Min: first Minimum Sq ge and phi eq zero definite
-- statement:
--   The Definite Min construction uses the first Minimum Sq ge and phi eq zero definite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/FirstMinimumSqGeAndPhiEqZeroDefinite.lean#L272-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/FirstMinimumSqGeAndPhiEqZeroDefinite.lean#L272-L282

import Mathlib
import Definitions.hex_19.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_IsBlockProd
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_eb.hex_84.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_SWEqSOf
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_1f.hex_2c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LiftIndexPowFourLeDegree
import Definitions.hex_bf.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupGenTies
import Definitions.hex_4b.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaWeightBounds
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_75.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FinrankMulDiscrRpowLeSumSqOfMemTraceDual
import Definitions.hex_d1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumSqGeAndPhiEqZeroDefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.L2.Pj GlobalTheory.RunIn GlobalTheory.BlockTh GlobalTheory.EtaAn ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped ComplexConjugate nonZeroDivisors
open GlobalTheory GlobalTheory.DefiniteMin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.DefiniteMin.firstMinimumSq_ge_and_phi_eq_zero_definite :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : FD.Data E r), 0 < r → X.p0 = 0 → (∀ u ∈ X.Λ, ∀ v ∈ X.Λ, ∃ k : ℤ, Algebra.trace ℚ E (X.ξ0 * FD.herm X.Gm u v) = k) → ∀ x ∈ X.dom, 2 * (I2.PT.f E : ℝ) / I2.PT.rd E ≤ X.firstMinimumSq x ∧ ∀ (q : ℕ) (R0 : ℝ), 1 ≤ I2.PT.rd E → 0 < q → 1 ≤ I2.b0 (E := E) q R0 → I2.phiFD X (I2.th (E := E) q R0) x = 0 := by sorry
