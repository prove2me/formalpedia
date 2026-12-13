-- Prove2me | Theorems.hex_59.hex_12.Thm_TransducerLCU_cayleySelectSandwich
-- name    : TransducerLCU.cayleySelectSandwich
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-12-13T13:10:38.468043+00:00
-- url     : https://prove2.me/theorems/5912155e-3aea-52ac-ba3c-f7f91c74cc89
-- title:
--   Single shared-select query for the Cayley clock
-- statement:
--   For a shared-slot family and a fixed index-register unitary, the Cayley clock unitary is a product of two fixed unitary gates around a single coherent select. In the middle factor, the select acts on the old slot sector and identity acts on the clock-zero sector. The identity of matrices holds for all primitive matrices. This is the circuit implementation from Theorem 4.1 and does not require the branch signal matrices or the probability distribution.
-- source:
--   Auxiliary construction for arXiv:2609.40073v1, Sec. 4.1 and Assumption 2.1.

import Mathlib
import Definitions.hex_30.hex_ad.Def_TransducerLCU_CayleyTransducer

open Matrix TransducerLCU

theorem TransducerLCU.cayleySelectSandwich
    {Sys Sig Ix : Type} [Fintype Sys] [DecidableEq Sys] [Fintype Sig]
    [DecidableEq Sig] [Fintype Ix] [DecidableEq Ix] (i0 : Ix) (sig0 : Sig) {r : ℕ}
    (D : SharedCircuits (Sig × Sys) Ix r) (Up : Matrix Ix Ix ℂ)
    (hUp : Up ∈ Matrix.unitaryGroup Ix ℂ) :
    ∃ W₀ W₁ : Matrix ((Ix × (Sig × Sys)) ⊕ (D.SelIdx × (Sig × Sys)))
        ((Ix × (Sig × Sys)) ⊕ (D.SelIdx × (Sig × Sys))) ℂ,
      W₀ ∈ Matrix.unitaryGroup _ ℂ ∧ W₁ ∈ Matrix.unitaryGroup _ ℂ ∧
      ∀ P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ,
        cayleyS D i0 sig0 Up P = W₁ * Matrix.fromBlocks 1 0 0 (D.selQ P) * W₀ := by sorry
