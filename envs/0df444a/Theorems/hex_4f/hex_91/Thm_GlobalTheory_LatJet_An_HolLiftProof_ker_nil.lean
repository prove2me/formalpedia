-- Prove2me | Theorems.hex_4f.hex_91.Thm_GlobalTheory_LatJet_An_HolLiftProof_ker_nil
-- name    : GlobalTheory.LatJet.An.HolLiftProof.ker_nil
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:14:16.027251+00:00
-- url     : https://prove2.me/theorems/4f918015-cda4-5a82-828d-d268bed2cd85
-- title:
--   Hol Lift Proof: ker nil
-- statement:
--   The Hol Lift Proof construction uses the ker nil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitOfPiNeZero.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitOfPiNeZero.lean#L18-L33

import Mathlib
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_69.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HasAlgebraicChartsOfIsStandardSmooth
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitOfPiNeZero
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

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

theorem GlobalTheory.LatJet.An.HolLiftProof.ker_nil (I : Type) [Fintype I] (n : ℕ) (J : JetRing ℂ I n) : IsNilpotent (RingHom.ker J.π) := by sorry
