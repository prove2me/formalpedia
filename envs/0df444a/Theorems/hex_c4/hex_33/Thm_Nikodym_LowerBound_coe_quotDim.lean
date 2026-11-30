-- Prove2me | Theorems.hex_c4.hex_33.Thm_Nikodym_LowerBound_coe_quotDim
-- name    : Nikodym.LowerBound.coe_quotDim
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:23:40.781443+00:00
-- url     : https://prove2.me/theorems/c4335a5c-8c77-5944-9aad-6566004bfd94
-- title:
--   Lower Bound: coe quot Dim
-- statement:
--   Blueprint A01: for a proper ideal `I`, `quotDim I` is the Krull dimension of `P_d ⧸ I`
--   (no junk value occurs).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L78-L90
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L78-L90

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.coe_quotDim (I : Ideal (MvPolynomial (Fin d) K)) (hI : I ≠ ⊤) :
    (quotDim I : WithBot ℕ∞) = ringKrullDim (MvPolynomial (Fin d) K ⧸ I) := by sorry
