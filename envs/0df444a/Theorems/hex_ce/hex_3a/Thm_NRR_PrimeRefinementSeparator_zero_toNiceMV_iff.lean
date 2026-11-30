-- Prove2me | Theorems.hex_ce.hex_3a.Thm_NRR_PrimeRefinementSeparator_zero_toNiceMV_iff
-- name    : NRR.PrimeRefinementSeparator.zero_toNiceMV_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:16:01.938506+00:00
-- url     : https://prove2.me/theorems/ce3aa772-240e-543a-b061-79903708c216
-- title:
--   Prime Refinement Separator: zero to Nice MV iff
-- statement:
--   A zero of the output function is exactly a point of the separator carrier.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/SeparatorCertificate.lean#L59-L63
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/SeparatorCertificate.lean#L59-L63

import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
import Definitions.hex_6e.hex_08.Def_NRR_Multivalued_Separator_ToNiceMV
import Definitions.hex_43.hex_a3.Def_NRR_Multivalued_Separator_Fibers
import Definitions.hex_d6.hex_97.Def_NRR_EMP_VariableBody_Partition
import Definitions.hex_a0.hex_52.Def_NRR_PrimeRefinement_SeparatorCertificate
import Theorems.hex_9d.hex_57.Thm_NRR_TopBottomSeparator_zero_toNiceMV_iff

set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeRefinementSeparator
variable {M : PrimeConfigurationModel hp} {hA : 0 < A}
variable {φ : NiceMV (BodySpace K (A / (p : ℝ)))}
variable (S : PrimeRefinementSeparator (hp := hp) (K := K) (A := A)
  (M := M) (hA := hA) φ)

theorem NRR.PrimeRefinementSeparator.zero_toNiceMV_iff
    [Nonempty (BodySpace K A)]
    (C : BodySpace K A) (y : SignedInterval) :
    S.toNiceMV.Zero C y ↔ (C, y) ∈ S.separator.carrier := by sorry
