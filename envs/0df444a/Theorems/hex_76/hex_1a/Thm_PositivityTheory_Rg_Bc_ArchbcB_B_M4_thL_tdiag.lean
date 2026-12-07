-- Prove2me | Theorems.hex_76.hex_1a.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_thL_tdiag
-- name    : PositivityTheory.Rg.Bc.ArchbcB.B.M4.thL_tdiag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:32:53.648252+00:00
-- url     : https://prove2.me/theorems/761ac260-04c5-5746-ba6e-2fd2ba7d13e6
-- title:
--   M4: th L tdiag
-- statement:
--   The M4 construction uses the th L tdiag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/HilbertNinetyNorms/ThetaFacts.lean#L196-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/HilbertNinetyNorms/ThetaFacts.lean#L196-L209

import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_af.hex_fe.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_CosetMap
import Definitions.hex_7d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalConjugationInvolutiveValuationPreservingStatement
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_ef.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriAndMaximalCompactCriteriaStatement
import Definitions.hex_89.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagonalTorusCommutativeStatement
import Definitions.hex_ad.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_ThetaFacts
import Theorems.hex_20.hex_41.Thm_GlobalTheory_InertThetaCompare_Good_rev
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Matrix
open GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG GlobalTheory.PRep GlobalTheory.SmGL
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem PositivityTheory.Rg.Bc.ArchbcB.B.M4.thL_tdiag (w : Pl E) (hw : ¬ IsSplitAt w) (ϖ : (w.adicCompletion E)ˣ)
    (hϖ : cj w (ϖ : w.adicCompletion E) = ϖ) (n : ℕ) (y : Fin n → ℤ) :
    thL n w (tdiag ϖ y) = tdiag ϖ (fun i => -y i.rev) := by sorry
