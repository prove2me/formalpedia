-- Prove2me | Theorems.hex_58.hex_72.Thm_GlobalTheory_CompanionTheory_RealArchimedeanCharacter_gamma_const
-- name    : GlobalTheory.CompanionTheory.RealArchimedeanCharacter.gamma_const
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:15.882326+00:00
-- url     : https://prove2.me/theorems/5872ee23-eed9-539f-9873-4dc58f9a460e
-- title:
--   Real Archimedean Character: gamma const
-- statement:
--   The Real Archimedean Character construction uses the gamma const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanLocalIntegral.lean#L341-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanLocalIntegral.lean#L341-L369

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_19.hex_f1.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInfinite
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_5d.hex_19.Def_GroundTheory_GlobalFields_TateThesis_FiniteOrderParams
import Definitions.hex_0a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanLocalIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealArchimedeanCharacter
open Ad3 Ad3.R
open RationalIdeles (realEquiv realUnitsEquiv)

theorem GlobalTheory.CompanionTheory.RealArchimedeanCharacter.gamma_const (k : ℕ) (s : ℂ) :
    Complex.Gammaℝ (2 * s) * ((1 / (4 * Real.pi : ℂ)) ^ (s + k - 1) * Complex.Gamma (s + k - 1)) = CC k * GG k s := by sorry
