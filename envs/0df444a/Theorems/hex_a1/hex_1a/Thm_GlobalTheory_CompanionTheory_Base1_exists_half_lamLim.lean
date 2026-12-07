-- Prove2me | Theorems.hex_a1.hex_1a.Thm_GlobalTheory_CompanionTheory_Base1_exists_half_lamLim
-- name    : GlobalTheory.CompanionTheory.Base1.exists_half_lamLim
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:04:49.003343+00:00
-- url     : https://prove2.me/theorems/a11aa9c1-66ae-5638-a1bc-0689c72d85ef
-- title:
--   Base1: exists half lam Lim
-- statement:
--   The Base1 construction uses the exists half lam Lim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelWeilRankOneBaseCase.lean#L72-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelWeilRankOneBaseCase.lean#L72-L79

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
variable (F E)

theorem GlobalTheory.CompanionTheory.Base1.exists_half_lamLim : ∃ c : ℝ≥0, ∀ Λ : ℂ, IsLamLim F E Λ → ((c : ℝ) : ℂ) = Λ / 2 := by sorry
