-- Prove2me | Theorems.hex_82.hex_19.Thm_GlobalTheory_CompanionTheory_SiegLoc_UnimodSeries_isUnimod_one
-- name    : GlobalTheory.CompanionTheory.SiegLoc.UnimodSeries.isUnimod_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:08:42.008423+00:00
-- url     : https://prove2.me/theorems/82197146-9716-59c1-9192-4dc4e4bf7338
-- title:
--   Unimod Series: is Unimod one
-- statement:
--   The Unimod Series construction uses the is Unimod one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedFormulaPolynomialGen.lean#L88-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedFormulaPolynomialGen.lean#L88-L89

import Mathlib
import Definitions.hex_91.hex_52.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenOf
import Definitions.hex_41.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardPreimageHom
import Definitions.hex_a3.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeriesEqDens
import Definitions.hex_d1.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianCharacterOrthogonality
import Definitions.hex_6d.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianRepCountFourierExpansion
import Definitions.hex_06.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedFormulaPolynomialGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory.PfSWUS.Loc GlobalTheory.CompanionTheory.LocalDens Filter Topology Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegLoc GlobalTheory.CompanionTheory.SiegLoc.UnimodSeries
variable {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.SiegLoc.UnimodSeries.isUnimod_one (σ : R →+* R) (m : ℕ) : IsUnimod σ (1 : Matrix (Fin m) (Fin m) R) := by sorry
