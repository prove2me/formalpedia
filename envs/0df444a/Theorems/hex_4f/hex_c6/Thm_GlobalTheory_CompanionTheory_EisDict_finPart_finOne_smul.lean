-- Prove2me | Theorems.hex_4f.hex_c6.Thm_GlobalTheory_CompanionTheory_EisDict_finPart_finOne_smul
-- name    : GlobalTheory.CompanionTheory.EisDict.finPart_finOne_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:22:54.394994+00:00
-- url     : https://prove2.me/theorems/4fc64dbb-7399-5f72-9d44-f2c72aecb750
-- title:
--   Eis Dict: fin Part fin One smul
-- statement:
--   The Eis Dict construction uses the fin Part fin One smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalGlobalDictionary.lean#L37-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalGlobalDictionary.lean#L37-L47

import Mathlib
import Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
import Definitions.hex_7a.hex_b1.Def_Development_WeilBound_ThetaLifts_SmallCones_TateAbs
import Definitions.hex_8a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGlobalDictionary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisDict
open scoped TensorProduct NNReal Matrix NumberField.AdeleRing
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
open PositivityTheory.RgEis
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.EisDict.finPart_finOne_smul (z : AE F E) :
    HeckeCharacterZeroLocus.ThmBIn.finPart F E (finOne F • z) = HeckeCharacterZeroLocus.ThmBIn.finPart F E z := by sorry
