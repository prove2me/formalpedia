-- Prove2me | Theorems.hex_64.hex_76.Thm_GlobalTheory_CompanionTheory_UnifFix_conj_real
-- name    : GlobalTheory.CompanionTheory.UnifFix.conj_real
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:27:51.921756+00:00
-- url     : https://prove2.me/theorems/647676af-12c9-5b76-976d-8a62a4f3ab8d
-- title:
--   Unif Fix: conj real
-- statement:
--   The Unif Fix construction uses the conj real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformizerExists.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformizerExists.lean#L12-L14

import Mathlib
import Definitions.hex_6d.hex_3b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_IsPairLevel
import Definitions.hex_f7.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerExists
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_46.hex_73.Thm_Formalism_FourierDecayAlt_P_S6x1_conj_real
import Theorems.hex_e6.hex_89.Thm_Formalism_FourierDecayAlt_P_S6x2_conj_real
import Theorems.hex_89.hex_2e.Thm_Formalism_FourierDecayAlt_P_S6x5_conj_real
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.BCT Formalism.L2.Host PositivityTheory.Rg.BcB.F.Ex0 PositivityTheory.Rg.Bc.ArchbcB.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnifFix
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CompanionTheory.UnifFix.conj_real (x : maximalRealSubfield E) :
    IsCMField.complexConj E (algebraMap (maximalRealSubfield E) E x) = algebraMap (maximalRealSubfield E) E x := by sorry
