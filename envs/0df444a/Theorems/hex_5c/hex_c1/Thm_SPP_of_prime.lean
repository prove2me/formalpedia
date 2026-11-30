-- Prove2me | Theorems.hex_5c.hex_c1.Thm_SPP_of_prime
-- name    : SPP.of_prime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T08:11:36.156657+00:00
-- url     : https://prove2.me/theorems/5cc10076-47f5-4bff-a143-1f0a1f87df69
-- title:
--   SPP: of prime
-- statement:
--   A prime is a strong probable prime to any nonzero base.
--
--   Source: https://github.com/hanwenzhu/miller-rabin/blob/9042c23578732ec7a8609ea8a569f58d81614c8c/MillerRabin/StrongProbable.lean#L139-L141
-- source:
--   https://github.com/hanwenzhu/miller-rabin/blob/9042c23578732ec7a8609ea8a569f58d81614c8c/MillerRabin/StrongProbable.lean#L139-L141

import Mathlib
import Definitions.hex_d1.hex_d5.Def_MillerRabin_Mathlib_Data_Fintype_Units
import Definitions.hex_53.hex_2a.Def_MillerRabin_Mathlib_Algebra_Group_Subgroup_Lattice
import Definitions.hex_f3.hex_a3.Def_MillerRabin_FermatProbable
import Definitions.hex_6d.hex_fe.Def_MillerRabin_Lemmas
import Definitions.hex_70.hex_bd.Def_MillerRabin_Val2
import Definitions.hex_be.hex_66.Def_MillerRabin_StrongProbable
import Theorems.hex_76.hex_61.Thm_FPP_of_prime

set_option autoImplicit false
open Nat
open SPP

theorem SPP.of_prime {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    SPP p a := by sorry
