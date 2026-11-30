-- Prove2me | Theorems.hex_bd.hex_cf.Thm_Nikodym_LowerBound_PrivateFamily_carrier_bound
-- name    : Nikodym.LowerBound.PrivateFamily.carrier_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:57:05.980501+00:00
-- url     : https://prove2.me/theorems/bdcfede3-4a0c-5e52-be2c-054d3d8e536d
-- title:
--   Private Family: carrier bound
-- statement:
--   Blueprint C09: the integer-power carrier theorem. For `d ≥ 2`, `C = 8 d² + 1`, `k ≥ 1`, a
--   prime `I` of quotient dimension `k` and degree `Δ`, and a private family of `L` lines lying on `I`,
--   `L ^ (2 ^ (k - 1)) * q ≤ (C Δ) ^ (2 ^ (k - 1)) * q ^ (k 2 ^ (k - 1))`. The statement is
--   universally quantified over the index type of the family, since the inductive step passes to a
--   subfamily.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/CarrierBound.lean#L96-L161
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/CarrierBound.lean#L96-L161

import Definitions.hex_69.hex_24.Def_Nikodym_LowerBound_Counting_Points
import Definitions.hex_47.hex_93.Def_Nikodym_LowerBound_InterpolationCut
import Definitions.hex_33.hex_63.Def_Nikodym_LowerBound_Arithmetic_Multiplicity
import Definitions.hex_6a.hex_c8.Def_Nikodym_LowerBound_Counting_Components
import Definitions.hex_15.hex_6c.Def_Nikodym_LowerBound_Counting_Curves
import Definitions.hex_68.hex_fb.Def_Nikodym_LowerBound_CarrierBound
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
universe u
variable {K : Type*} [Field K] {d : ℕ} {F : Type*} [Field F] [Fintype F] [Algebra F K]

theorem Nikodym.LowerBound.PrivateFamily.carrier_bound (H : AlgebraInterface K d) (hd : 2 ≤ d)
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ {E : Type u} [Fintype E] (P : PrivateFamily F d E) {I : Ideal (MvPolynomial (Fin d) K)},
      I.IsPrime → quotDim I = k → (∀ e, I ≤ P.lineIdeal (K := K) e) →
      Fintype.card E ^ 2 ^ (k - 1) * Fintype.card F ≤
        ((8 * d ^ 2 + 1) * degree I) ^ 2 ^ (k - 1) * Fintype.card F ^ (k * 2 ^ (k - 1)) := by sorry
