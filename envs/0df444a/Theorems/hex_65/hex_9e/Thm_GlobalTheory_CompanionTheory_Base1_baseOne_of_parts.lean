-- Prove2me | Theorems.hex_65.hex_9e.Thm_GlobalTheory_CompanionTheory_Base1_baseOne_of_parts
-- name    : GlobalTheory.CompanionTheory.Base1.baseOne_of_parts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:04:20.62432+00:00
-- url     : https://prove2.me/theorems/659e52d5-38e3-5f1a-92fd-8189015c68be
-- title:
--   Base1: base One of parts
-- statement:
--   The Base1 construction uses the base One of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelWeilRankOneBaseCase.lean#L81-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelWeilRankOneBaseCase.lean#L81-L117

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_78.hex_76.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianOneByOneIsScalarStatement
import Definitions.hex_15.hex_0e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_EulerProductMeasureZeroStatement
import Definitions.hex_d3.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilRankOneBaseCase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open scoped TensorProduct ENNReal NNReal Matrix
open PositivityTheory.SiegelWeilFormula.Densx PositivityTheory.Rg.Base1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Base1
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.Base1.baseOne_of_parts : Prop1 → Simil → Hasse → Cnt → PositivityTheory.SiegelWeilFormula.Densx.BaseOne := by sorry
