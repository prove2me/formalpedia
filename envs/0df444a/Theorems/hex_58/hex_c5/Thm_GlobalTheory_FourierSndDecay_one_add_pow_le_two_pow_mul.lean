-- Prove2me | Theorems.hex_58.hex_c5.Thm_GlobalTheory_FourierSndDecay_one_add_pow_le_two_pow_mul
-- name    : GlobalTheory.FourierSndDecay.one_add_pow_le_two_pow_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:56:08.875394+00:00
-- url     : https://prove2.me/theorems/58c555cf-cc91-54cf-985e-a4ec23cd5c3d
-- title:
--   Fourier Snd Decay: one add pow le two pow mul
-- statement:
--   The Fourier Snd Decay construction uses the one add pow le two pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFourierSecondVariableRapidDecay.lean#L33-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFourierSecondVariableRapidDecay.lean#L33-L45

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_4a.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFourierSecondVariableRapidDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct FourierTransform
open MeasureTheory GroundTheory.Automorphic.GJMatrix
open scoped ContDiff
open GlobalTheory GlobalTheory.FourierSndDecay

theorem GlobalTheory.FourierSndDecay.one_add_pow_le_two_pow_mul (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    (1 + t) ^ n ≤ 2 ^ n * (1 + t ^ n) := by sorry
