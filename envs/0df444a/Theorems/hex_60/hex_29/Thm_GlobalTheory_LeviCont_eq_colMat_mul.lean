-- Prove2me | Theorems.hex_60.hex_29.Thm_GlobalTheory_LeviCont_eq_colMat_mul
-- name    : GlobalTheory.LeviCont.eq_colMat_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:22:34.246532+00:00
-- url     : https://prove2.me/theorems/6029c99b-2ce8-52f9-8c4b-37c93a5183fd
-- title:
--   Levi Cont: eq col Mat mul
-- statement:
--   The Levi Cont construction uses the eq col Mat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousLevi.lean#L135-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousLevi.lean#L135-L141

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

theorem GlobalTheory.LeviCont.eq_colMat_mul {A : Type} [CommRing A] {n₁ : ℕ} (Q R : Matrix (Fin (n₁ + 2)) (Fin (n₁ + 2)) A) (hQR : Q * R = 1)
    (ι : Matrix (Fin (n₁ + 2)) (Fin n₁) A) (x y : Fin (n₁ + 2) → A) (hQ : Q = colMat ι x y)
    (T : Matrix (Fin (n₁ + 2)) (Fin (n₁ + 2)) A) (Mh : Matrix (Fin n₁) (Fin n₁) A)
    (hx : T *ᵥ x = x) (hy : T *ᵥ y = y) (hι : T * ι = ι * Mh) : T = colMat (ι * Mh) x y * R := by sorry
