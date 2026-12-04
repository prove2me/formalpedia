-- Prove2me | Theorems.hex_84.hex_a3.Thm_PositivityTheory_Xgn_DegreeMultiplicationNorm_pow_eq_norm
-- name    : PositivityTheory.Xgn.DegreeMultiplicationNorm.pow_eq_norm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:15:57.828517+00:00
-- url     : https://prove2.me/theorems/84a30d85-f1fa-5151-8366-097c43357d0a
-- title:
--   Degree Multiplication Norm: pow eq norm
-- statement:
--   The Degree Multiplication Norm construction uses the pow eq norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/DegreeMultiplicationNorm.lean#L73-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/DegreeMultiplicationNorm.lean#L73-L141

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_a1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsAbelianVariety
import Definitions.hex_98.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankSecPullSandwich
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_5e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHighTwistSectionNeZeroStatement
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_95.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPositiveDefiniteQuadraticFormEndomorphisms
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_e0.hex_d2.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_DegreeMultiplicationNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.DegreeMultiplicationNorm
open NumberField

theorem PositivityTheory.Xgn.DegreeMultiplicationNorm.pow_eq_norm {E : Type} [Field E] [NumberField E] (deg : 𝓞 E → ℕ) (e C : ℕ)
    (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → deg (a * b) = deg a * deg b) (hpos : ∀ a, a ≠ 0 → 1 ≤ deg a)
    (hnat : ∀ n : ℕ, n ≠ 0 → deg n = n ^ e)
    (hb : ∀ (T : ℕ) (c : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → ℤ), (∀ i, (c i).natAbs ≤ T) →
      ∑ i, c i • RingOfIntegers.basis E i ≠ 0 → deg (∑ i, c i • RingOfIntegers.basis E i) ≤ C * T ^ e)
    (a : 𝓞 E) (ha : a ≠ 0) : deg a ^ Module.finrank ℚ E = (Algebra.norm ℤ a).natAbs ^ e := by sorry
