-- Prove2me | Theorems.hex_50.hex_a0.Thm_GlobalTheory_CompanionTheory_RgEisCM_continuous_glEquiv
-- name    : GlobalTheory.CompanionTheory.RgEisCM.continuous_glEquiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:38:48.748898+00:00
-- url     : https://prove2.me/theorems/50a0cef9-1bd0-503d-b6d6-82fa0584c61a
-- title:
--   Rg Eis CM: continuous gl Equiv
-- statement:
--   The Rg Eis CM construction uses the continuous gl Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantMultiplierGood.lean#L60-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantMultiplierGood.lean#L60-L61

import Mathlib
import Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
import Definitions.hex_5d.hex_cf.Def_Development_AutomorphicArithmetic_LocalEmbeddings_OppLagr
import Definitions.hex_fd.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantMultiplierGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisCM
open scoped TensorProduct NNReal Matrix NumberField.AdeleRing
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory.RgEis
variable {R R' : Type} [CommRing R] [CommRing R'] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {E : Type} [Field E]
variable [TopologicalSpace R] [TopologicalSpace R']

theorem GlobalTheory.CompanionTheory.RgEisCM.continuous_glEquiv (e : R ≃+* R') (h : Continuous e) : Continuous (glEquiv (ι := ι) e) := by sorry
