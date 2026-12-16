-- Prove2me | Theorems.hex_cc.hex_a6.Thm_GlobalTheory_LatJet_An_HolLiftProof_isUnit_of_pi_ne_zero
-- name    : GlobalTheory.LatJet.An.HolLiftProof.isUnit_of_pi_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:38:34.527566+00:00
-- url     : https://prove2.me/theorems/cca6bc7a-bdc7-5075-a65e-16efe7576ba5
-- title:
--   Hol Lift Proof: is Unit of pi ne zero
-- statement:
--   The Hol Lift Proof construction uses the is Unit of pi ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitOfPiNeZero.lean#L131-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitOfPiNeZero.lean#L131-L148

import Mathlib
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_69.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HasAlgebraicChartsOfIsStandardSmooth
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitOfPiNeZero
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
open GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatJet.An
open scoped Topology
open GlobalTheory GlobalTheory.LatJet GlobalTheory.LatJet.An GlobalTheory.LatJet.An.HolLiftProof
open GlobalTheory.AffinePoints
variable {I : Type} [Fintype I] {n : ℕ}

theorem GlobalTheory.LatJet.An.HolLiftProof.isUnit_of_pi_ne_zero (J : JetRing ℂ I n) (x : J.B) (hx : J.π x ≠ 0) : IsUnit x := by sorry
