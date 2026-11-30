-- Prove2me | Theorems.hex_cc.hex_d4.Thm_NRR_PrimeRefinementSeparator_zero_lifts_to_partition_witness
-- name    : NRR.PrimeRefinementSeparator.zero_lifts_to_partition_witness
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:15:44.060133+00:00
-- url     : https://prove2.me/theorems/ccd44531-ac87-5a99-81b7-a1b31868c888
-- title:
--   Prime Refinement Separator: zero lifts to partition witness
-- statement:
--   The stronger witness form of `zero_lifts_to_all_children`, retaining the canonical power
--   partition and its cover/null-overlap/equal-area proofs.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/SeparatorCertificate.lean#L82-L93
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/SeparatorCertificate.lean#L82-L93

import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
import Definitions.hex_6e.hex_08.Def_NRR_Multivalued_Separator_ToNiceMV
import Definitions.hex_43.hex_a3.Def_NRR_Multivalued_Separator_Fibers
import Definitions.hex_d6.hex_97.Def_NRR_EMP_VariableBody_Partition
import Definitions.hex_a0.hex_52.Def_NRR_PrimeRefinement_SeparatorCertificate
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

theorem NRR.PrimeRefinementSeparator.zero_lifts_to_partition_witness
    [Nonempty (BodySpace K A)]
    {C : BodySpace K A} {y : SignedInterval}
    (hy : S.toNiceMV.Zero C y) :
    ∃ x : M.Point,
      ∃ W : EMP.VariableBody.Witness M.sites hA hp.pos (C, x),
        ∀ i : Fin p, φ.Zero (W.child i) y := by sorry
