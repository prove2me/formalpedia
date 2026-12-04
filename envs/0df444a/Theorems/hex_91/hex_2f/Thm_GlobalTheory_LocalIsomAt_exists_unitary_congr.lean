-- Prove2me | Theorems.hex_91.hex_2f.Thm_GlobalTheory_LocalIsomAt_exists_unitary_congr
-- name    : GlobalTheory.LocalIsomAt.exists_unitary_congr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:09:13.975935+00:00
-- url     : https://prove2.me/theorems/912f1195-c600-516e-986f-70bcdd524424
-- title:
--   Local Isom At: exists unitary congr
-- statement:
--   The Local Isom At construction uses the exists unitary congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsCoprimeScaledIsometrySameSignature.lean#L18-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsCoprimeScaledIsometrySameSignature.lean#L18-L64

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_3b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsScaledIsometry
import Definitions.hex_88.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormTheoremQuadraticExtension
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Definitions.hex_ec.hex_30.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryGroupWeakApproximationAtPrimes
import Definitions.hex_ba.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoprimeScaledIsometrySameSignature
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Matrix
open GlobalTheory GlobalTheory.LocalIsomAt

theorem GlobalTheory.LocalIsomAt.exists_unitary_congr {K R : Type} [Field K] [CharZero K] [CommRing R] (ι : K →+* R) (c : K →+* K)
    (σ : R →+* R) (hσι : ∀ x, σ (ι x) = ι (c x)) (hc : ∀ x, c (c x) = x) (hσ : ∀ x, σ (σ x) = x) {n : ℕ}
    (G : Matrix (Fin n) (Fin n) K) (hG : (G.map c)ᵀ = G) (hdet : G.det ≠ 0) (O : Subring R)
    (hO : ∀ z ∈ O, σ z ∈ O) (happ : ∀ z : R, ∃ x : K, ι x - z ∈ O)
    (hb : ∀ M : Matrix (Fin n) (Fin n) R, ∃ d : ℕ, 0 < d ∧ d • M ∈ (O.matrix : Subring (Matrix (Fin n) (Fin n) R)))
    (N : ℕ) (hN : 0 < N) (hJ : ∀ z ∈ O, ∃ w ∈ O, (1 + N • z) * w = 1)
    (g h : Matrix (Fin n) (Fin n) R) (hg : h * g = 1) (hh : hᵀ * G.map ι * h.map σ = G.map ι)
    (lam : K) (hlam : lam * c lam = 1) (hu : IsUnit (1 + ι lam • h)) (D : ℕ) (hD : 0 < D) :
    ∃ γ : Matrix (Fin n) (Fin n) K, γᵀ * G * γ.map c = G ∧
      ∃ X ∈ (O.matrix : Subring (Matrix (Fin n) (Fin n) R)), γ.map ι * g - 1 = D • X := by sorry
