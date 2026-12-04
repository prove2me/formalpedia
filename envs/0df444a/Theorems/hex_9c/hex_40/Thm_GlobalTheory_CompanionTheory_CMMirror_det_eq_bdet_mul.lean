-- Prove2me | Theorems.hex_9c.hex_40.Thm_GlobalTheory_CompanionTheory_CMMirror_det_eq_bdet_mul
-- name    : GlobalTheory.CompanionTheory.CMMirror.det_eq_bdet_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:25:32.504883+00:00
-- url     : https://prove2.me/theorems/9c4013e0-a09f-5194-b587-51a35184f1e8
-- title:
--   CMMirror: det eq bdet mul
-- statement:
--   The CMMirror construction uses the det eq bdet mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantMultiplierMirabolic.lean#L100-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantMultiplierMirabolic.lean#L100-L118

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

theorem GlobalTheory.CompanionTheory.CMMirror.det_eq_bdet_mul (s : Set ι) (p : GL ι R) (hp : p ∈ stab R s) :
    Matrix.GeneralLinearGroup.det p = bdet s p * bdet sᶜ p := by sorry
