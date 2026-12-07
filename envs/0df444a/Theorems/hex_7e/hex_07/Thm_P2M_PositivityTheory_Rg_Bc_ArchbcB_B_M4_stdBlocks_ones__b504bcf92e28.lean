-- Prove2me | Theorems.hex_7e.hex_07.Thm_P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_stdBlocks_ones__b504bcf92e28
-- name    : P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_stdBlocks_ones__b504bcf92e28
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:31:36.410775+00:00
-- url     : https://prove2.me/theorems/7e07b886-822c-5a21-86a7-112cfeda592d
-- title:
--   P2 M Positivity Theory Rg Bc Archbc B B M4 std Blocks ones  b504bcf92e28: P2 M Positivity Theory Rg Bc Archbc B B M4 std Blocks ones  b504bcf92e28
-- statement:
--   The P2 M Positivity Theory Rg Bc Archbc B B M4 std Blocks ones  b504bcf92e28 construction uses the P2 M Positivity Theory Rg Bc Archbc B B M4 std Blocks ones  b504bcf92e28 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/HilbertNinetyNorms/ThetaFacts.lean#L71-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/HilbertNinetyNorms/ThetaFacts.lean#L71-L79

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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_stdBlocks_ones__b504bcf92e28 (N : ℕ) (a : Fin N) (i : Fin (PositivityTheory.Lbc.ones N a)) :
    stdBlocks (PositivityTheory.Lbc.ones N) (PositivityTheory.Lbc.sum_ones N) ⟨a, i⟩ = a := by sorry

alias «PositivityTheory».«Rg».«Bc».«ArchbcB».«B».«M4».«stdBlocks_ones'» := P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_stdBlocks_ones__b504bcf92e28
