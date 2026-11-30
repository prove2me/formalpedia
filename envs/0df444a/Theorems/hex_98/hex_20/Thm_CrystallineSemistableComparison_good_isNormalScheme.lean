-- Prove2me | Theorems.hex_98.hex_20.Thm_CrystallineSemistableComparison_good_isNormalScheme
-- name    : CrystallineSemistableComparison.good_isNormalScheme
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:14:51.878997+00:00
-- url     : https://prove2.me/theorems/9820f72a-5a46-402b-b2bf-42a2450065e5
-- title:
--   Crystalline Semistable Comparison: good is Normal Scheme
-- statement:
--   The Crystalline Semistable Comparison construction uses the good is Normal Scheme property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/SsModelAlgebraMapInjective.lean#L76-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/SsModelAlgebraMapInjective.lean#L76-L86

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
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} [FiniteDimensional ℚ_[l] K]

theorem CrystallineSemistableComparison.good_isNormalScheme (M : Model l K) (hM : M.Good) : GlobalTheory.IsNormalScheme M.X := by sorry
