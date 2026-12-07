-- Prove2me | Theorems.hex_68.hex_28.Thm_P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_v_cj__cd53bd426501
-- name    : P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_v_cj__cd53bd426501
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:33:23.174804+00:00
-- url     : https://prove2.me/theorems/6828111a-572b-5cb1-a047-e18b637f574b
-- title:
--   P2 M Positivity Theory Rg Bc Archbc B B M4 v cj  cd53bd426501: P2 M Positivity Theory Rg Bc Archbc B B M4 v cj  cd53bd426501
-- statement:
--   The P2 M Positivity Theory Rg Bc Archbc B B M4 v cj  cd53bd426501 construction uses the P2 M Positivity Theory Rg Bc Archbc B B M4 v cj  cd53bd426501 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/HilbertNinetyNorms/ThetaFacts.lean#L28-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/HilbertNinetyNorms/ThetaFacts.lean#L28-L28

import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_af.hex_fe.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_CosetMap
import Definitions.hex_7d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalConjugationInvolutiveValuationPreservingStatement
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_ef.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriAndMaximalCompactCriteriaStatement
import Definitions.hex_89.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagonalTorusCommutativeStatement
import Definitions.hex_ad.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_ThetaFacts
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

theorem P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_v_cj__cd53bd426501 (w : Pl E) (x : w.adicCompletion E) : Valued.v (cj w x) = Valued.v x := by sorry

alias «PositivityTheory».«Rg».«Bc».«ArchbcB».«B».«M4».«v_cj'» := P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_v_cj__cd53bd426501
