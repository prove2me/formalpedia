-- Prove2me | Theorems.hex_63.hex_99.Thm_GlobalTheory_LeviCont_mul_inv_intertwine
-- name    : GlobalTheory.LeviCont.mul_inv_intertwine
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:22:22.317734+00:00
-- url     : https://prove2.me/theorems/63995bbc-fb17-5dce-8515-0751bae321d5
-- title:
--   Levi Cont: mul inv intertwine
-- statement:
--   The Levi Cont construction uses the mul inv intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousLevi.lean#L148-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousLevi.lean#L148-L154

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfSkewHermitianSelfDualLatticeSpace
import Definitions.hex_db.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviCont

theorem GlobalTheory.LeviCont.mul_inv_intertwine {A : Type} [CommRing A] {m n₁ : ℕ} (T T' : Matrix (Fin m) (Fin m) A)
    (Mh Mh' : Matrix (Fin n₁) (Fin n₁) A) (ι : Matrix (Fin m) (Fin n₁) A) (hTT : T' * T = 1) (hMM : Mh * Mh' = 1)
    (hι : T * ι = ι * Mh) : T' * ι = ι * Mh' := by sorry
