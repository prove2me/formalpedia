-- Prove2me | Theorems.hex_be.hex_c4.Thm_GlobalTheory_CartanFrame_exists_conjTranspose_mul_self_of_psd
-- name    : GlobalTheory.CartanFrame.exists_conjTranspose_mul_self_of_psd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:17:23.682809+00:00
-- url     : https://prove2.me/theorems/bec4164b-b2c2-54fe-a2b4-b025e10e12ba
-- title:
--   Cartan Frame: exists conj Transpose mul self of psd
-- statement:
--   The Cartan Frame construction uses the exists conj Transpose mul self of psd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanSkewHermitianNormalForm.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanSkewHermitianNormalForm.lean#L13-L18

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_98.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanSkewHermitianNormalForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CartanFrame
open Matrix
open scoped ComplexOrder

theorem GlobalTheory.CartanFrame.exists_conjTranspose_mul_self_of_psd {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.PosSemidef) :
    ∃ B : Matrix (Fin n) (Fin n) ℂ, T = Bᴴ * B := by sorry
