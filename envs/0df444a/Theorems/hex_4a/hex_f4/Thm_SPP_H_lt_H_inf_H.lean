-- Prove2me | Theorems.hex_4a.hex_f4.Thm_SPP_H_lt_H_inf_H
-- name    : SPP.H_lt_H_inf_H
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T08:10:02.225335+00:00
-- url     : https://prove2.me/theorems/4af4cc25-bac9-449c-9f4c-3bc33d614b8a
-- title:
--   SPP: H lt H inf H
-- statement:
--   The SPP construction uses the H lt H inf H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hanwenzhu/miller-rabin/blob/9042c23578732ec7a8609ea8a569f58d81614c8c/MillerRabin/StrongProbable.lean#L554-L558
-- source:
--   https://github.com/hanwenzhu/miller-rabin/blob/9042c23578732ec7a8609ea8a569f58d81614c8c/MillerRabin/StrongProbable.lean#L554-L558

import Mathlib
import Definitions.hex_d1.hex_d5.Def_MillerRabin_Mathlib_Data_Fintype_Units
import Definitions.hex_53.hex_2a.Def_MillerRabin_Mathlib_Algebra_Group_Subgroup_Lattice
import Definitions.hex_f3.hex_a3.Def_MillerRabin_FermatProbable
import Definitions.hex_6d.hex_fe.Def_MillerRabin_Lemmas
import Definitions.hex_70.hex_bd.Def_MillerRabin_Val2
import Definitions.hex_be.hex_66.Def_MillerRabin_StrongProbable
set_option autoImplicit false
open Nat
open SPP
open Subgroup
variable {n : ℕ}

theorem SPP.H_lt_H_inf_H {m₁ m₂ : ℕ} [NeZero n] (h₁ : 2 < m₁) (h₂ : 2 < m₂)
    (hc : m₁.Coprime m₂) (h : m₁ * m₂ ∣ n) :
    H h < H (dvd_of_mul_right_dvd h) ⊓ H (dvd_of_mul_left_dvd h) := by sorry
