-- Prove2me | Theorems.hex_d4.hex_c6.Thm_GlobalTheory_CompanionTheory_CMMirror_transpose_mem_unitary
-- name    : GlobalTheory.CompanionTheory.CMMirror.transpose_mem_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:25:48.664477+00:00
-- url     : https://prove2.me/theorems/d4c69445-df0e-5537-9c94-1c9528cf7692
-- title:
--   CMMirror: transpose mem unitary
-- statement:
--   The CMMirror construction uses the transpose mem unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantMultiplierMirabolic.lean#L120-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantMultiplierMirabolic.lean#L120-L127

import Mathlib
import Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
import Definitions.hex_bc.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantMultiplierMirabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CMMirror
open Matrix PositivityTheory.RgEis
open scoped NumberField.AdeleRing
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
variable {R R' : Type} [CommRing R] [CommRing R'] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.CMMirror.transpose_mem_unitary {ι : Type} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ} (h : U ∈ Matrix.unitaryGroup ι ℂ) :
    Uᵀ ∈ Matrix.unitaryGroup ι ℂ := by sorry
