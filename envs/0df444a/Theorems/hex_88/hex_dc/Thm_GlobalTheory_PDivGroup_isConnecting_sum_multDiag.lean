-- Prove2me | Theorems.hex_88.hex_dc.Thm_GlobalTheory_PDivGroup_isConnecting_sum_multDiag
-- name    : GlobalTheory.PDivGroup.isConnecting_sum_multDiag
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T10:14:24.205944+00:00
-- url     : https://prove2.me/theorems/88dc79c4-3a64-57a1-a58d-600484e271ad
-- title:
--   PDiv Group: is Connecting sum mult Diag
-- statement:
--   The PDiv Group construction uses the is Connecting sum mult Diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsConnectingSumMultDiag.lean#L85-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsConnectingSumMultDiag.lean#L85-L108

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_84.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BialgebraPullbackTwoConvMulSymmetricCocycle
import Definitions.hex_96.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConnectingSumMultDiag
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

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
open TensorProduct Coalgebra Bialgebra CategoryTheory WithConv
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv

theorem GlobalTheory.PDivGroup.isConnecting_sum_multDiag (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (hp : (p : R) = 0)
    (G : PDivGroup p R) (z : G.cocycles) :
    G.IsConnecting (Submodule.Quotient.mk z) (∑ i ∈ Finset.range p,
      Algebra.TensorProduct.lift (mulBy R (G.A 1) i : G.A 1 →ₐ[R] G.A 1) (AlgHom.id R _)
        (fun _ _ ↦ Commute.all _ _) (z.1 1)) := by sorry
