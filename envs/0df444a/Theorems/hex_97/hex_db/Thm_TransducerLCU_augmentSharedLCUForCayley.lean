-- Prove2me | Theorems.hex_97.hex_db.Thm_TransducerLCU_augmentSharedLCUForCayley
-- name    : TransducerLCU.augmentSharedLCUForCayley
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-12-13T12:57:23.591628+00:00
-- url     : https://prove2.me/theorems/97db81e7-2538-59a0-872e-6e8cbc056816
-- title:
--   Shared-slot augmentation for a public Hermitian offset
-- statement:
--   For a shared-slot family with Hermitian signal blocks, adjoin two free branches. Use a Hermitian unitary dilation of the public contraction for the offset branch and a zero signal block for the other. The enlarged family has a normalized distribution whose weighted signal block is the original weighted sum including the offset, divided by four times the total normalization. The maximum slot count is preserved, and the mean slot count equals the original weighted cost divided by four times the total normalization. The new shared select is two tensor copies of the original select in a fixed basis. The construction also provides a public unitary that prepares the distribution.
-- source:
--   Auxiliary construction for arXiv:2609.40073v1, Sec. 4.1 and Assumption 2.1.

import Mathlib
import Definitions.hex_30.hex_ad.Def_TransducerLCU_CayleyTransducer

open Matrix TransducerLCU
open scoped Matrix.Norms.L2Operator

theorem TransducerLCU.augmentSharedLCUForCayley
    (Sys Sig Ix : Type) [Fintype Sys] [DecidableEq Sys] [Fintype Sig] [DecidableEq Sig]
    [Fintype Ix] [DecidableEq Ix] (sig0 : Sig) (r : ℕ) (D : SharedCircuits (Sig × Sys) Ix r)
    (F : Matrix Sys Sys ℂ) (u : Ix → ℝ) (b : ℝ)
    (hF : Fᴴ = F) (hb : ‖F‖ ≤ b) (hu : ∀ j, 0 ≤ u j) (hD : 1 ≤ D.Cmax)
    (hR : 0 < b + ∑ j, u j) :
    let R : ℝ := b + ∑ j, u j
    let W : ℝ := ∑ j, u j * D.C j
    let O := D.SelIdx × (Sig × Sys)
    let Ix' := Ix ⊕ Fin 2
    let Sig' := Bool × Sig
    let i0 : Ix' := Sum.inr 0
    ∃ (D' : SharedCircuits (Sig' × Sys) Ix' r) (q : Ix' → ℝ)
      (Up : Matrix Ix' Ix' ℂ) (s : (D'.SelIdx × (Sig' × Sys)) ≃ O × Bool),
      D'.Cmax = D.Cmax ∧ (∀ j, 0 ≤ q j) ∧ (∑ j, q j) = 1 ∧
      (∑ j, q j * D'.C j) = W / (4 * R) ∧
      Up ∈ Matrix.unitaryGroup Ix' ℂ ∧ (∀ j, Up j i0 = (Real.sqrt (q j) : ℂ)) ∧
      (Nonempty O ∨ IsEmpty (Ix' × (Sig' × Sys))) ∧
      ∀ P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ,
        (∀ i, P i ∈ Matrix.unitaryGroup (Sig × Sys) ℂ) →
        (∀ j, IsHermitianBlockEncoding (D.U P j) sig0 (blockOf (D.U P j) sig0)) →
        let Y := ((4 * R)⁻¹ : ℂ) • (F + ∑ j, (u j : ℂ) • blockOf (D.U P j) sig0)
        D.selQ P ∈ Matrix.unitaryGroup O ℂ ∧ Yᴴ = Y ∧
        ∃ (P' : Fin r → Matrix (Sig' × Sys) (Sig' × Sys) ℂ) (H' : Ix' → Matrix Sys Sys ℂ),
          (∀ i, P' i ∈ Matrix.unitaryGroup (Sig' × Sys) ℂ) ∧
          (∀ j, IsHermitianBlockEncoding (D'.U P' j) (false, sig0) (H' j)) ∧
          D'.selQ P' = callOp s false (fun _ => true) (D.selQ P) ∧
          (∑ j, (q j : ℂ) • H' j) = Y := by sorry
