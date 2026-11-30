-- Prove2me | Theorems.hex_b7.hex_00.Thm_CrystallineSemistableComparison_ssModel_normal
-- name    : CrystallineSemistableComparison.ssModel_normal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:08:32.349201+00:00
-- url     : https://prove2.me/theorems/b700a1e8-e801-564f-a3fe-d90b46c496f7
-- title:
--   Crystalline Semistable Comparison: ss Model normal
-- statement:
--   The Crystalline Semistable Comparison construction uses the ss Model normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/SsModelAlgebraMapInjective.lean#L45-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/SsModelAlgebraMapInjective.lean#L45-L61

import Mathlib
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_24.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistable
import Definitions.hex_05.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIntegrallyClosedOfReducedQuotientLocalizationStatement
import Definitions.hex_ff.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemistableModelRingIsDomainStatement
import Definitions.hex_bb.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemistableSpecialFibrePropertyStatement
import Definitions.hex_53.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemistableGenericFibreLocalizationStatement
import Definitions.hex_68.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_NormLtOneOfIrreducible
import Definitions.hex_7e.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_SsModelAlgebraMapInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open CrystallineSemistableComparison
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O) (hϖ : Irreducible ϖ)
  (m r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ m)
include hϖ h1 h2

theorem CrystallineSemistableComparison.ssModel_normal (F : Type) [Field F] [Algebra O F] [IsLocalization.Away ϖ F] :
    IsDomain (GlobalTheory.Et.ssModel O ϖ m r) ∧ IsIntegrallyClosed (GlobalTheory.Et.ssModel O ϖ m r) := by sorry
