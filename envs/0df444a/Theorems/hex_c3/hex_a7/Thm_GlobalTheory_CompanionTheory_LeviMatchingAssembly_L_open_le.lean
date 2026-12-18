-- Prove2me | Theorems.hex_c3.hex_a7.Thm_GlobalTheory_CompanionTheory_LeviMatchingAssembly_L_open_le
-- name    : GlobalTheory.CompanionTheory.LeviMatchingAssembly.L_open_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T10:43:28.491204+00:00
-- url     : https://prove2.me/theorems/c3a7d483-3493-5280-8113-b1de6c1acf48
-- title:
--   Levi Matching Assembly: L open le
-- statement:
--   The Levi Matching Assembly construction uses the L open le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/LeviMatchingWords/LeviMatchingBlocks/StabilizerDilationWeightsDualIsotropicVector.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/LeviMatchingWords/LeviMatchingBlocks/StabilizerDilationWeightsDualIsotropicVector.lean#L31-L37

import Mathlib
import Definitions.hex_55.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviMatchingWords_MatchLM
import Definitions.hex_9b.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviMatchingWords_SplitPlaceGeneratorPowers
import Definitions.hex_b7.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchTorusOfTwistedMatching
import Definitions.hex_fb.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactMaximalPairPlace
import Definitions.hex_d3.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermLocallyConstant
import Definitions.hex_0a.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteUnitaryMultiplication
import Definitions.hex_93.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DoubleCosetMultiplication
import Definitions.hex_73.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingTransferOf
import Definitions.hex_a3.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermMultiplicative
import Definitions.hex_ad.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocMIterateDiag
import Definitions.hex_dd.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalOneOfLocalAlgebra
import Definitions.hex_0e.hex_cc.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviMatchingWords_LeviMatchingBlocks_StabilizerDilationWeightsDualIsotropicVector
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.Bc.ArchbcB.B
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviMatchingAssembly
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.MLM PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.BcN.F2 (mconv phi3 gconv leviOf IsHk)
open PositivityTheory.Rg.BcB.F.Eig (lconv)
open PositivityTheory.Rg.BcB.F.U (lpow lone)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.LeviMatchingAssembly.L_open_le (d : LocData E n) (hd : d.Ok) {a : ℕ} (ha : a ≤ n) {w : Pl E} (hw : w ∈ d.S₀ ∪ d.Bad) :
    IsOpen (d.L a w : Set (GLw a w × GLw (n - a) w)) ∧ d.L a w ≤ K2 a (n - a) w := by sorry
