-- Prove2me | Theorems.hex_a5.hex_a3.Thm_GlobalTheory_CompanionTheory_Mass_Rank_cfac_ne_zero
-- name    : GlobalTheory.CompanionTheory.Mass.Rank.cfac_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T13:37:12.22924+00:00
-- url     : https://prove2.me/theorems/a5a3ad7d-333d-5197-b059-5706c487bfcf
-- title:
--   Rank: cfac ne zero
-- statement:
--   The Rank construction uses the cfac ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LengthFormulaOfTotalMassOne.lean#L49-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LengthFormulaOfTotalMassOne.lean#L49-L66

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_c3.hex_4d.Def_Development_WeilBound_CoreStatements_ThetaDilations_ThetaLint
import Definitions.hex_3b.hex_ed.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilFormulaRange
import Definitions.hex_9c.hex_f2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SummableOneDivAbsNormSq
import Definitions.hex_32.hex_83.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_IntegralAlmostAllPlacesStatement
import Definitions.hex_78.hex_76.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianOneByOneIsScalarStatement
import Definitions.hex_3e.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VectorLengthFormulaOfParts
import Definitions.hex_2b.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cocompactness
import Definitions.hex_93.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFormulaOfTotalMassOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Mass GlobalTheory.CompanionTheory.Mass.Rank
open PositivityTheory.Rg.Base1 PositivityTheory.SiegelWeilFormula.Densx

theorem GlobalTheory.CompanionTheory.Mass.Rank.cfac_ne_zero {F : Type} (E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (v : HeightOneSpectrum (𝓞 F)) : cfac E v ≠ 0 := by sorry
