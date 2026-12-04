-- Prove2me | Theorems.hex_5e.hex_86.Thm_GlobalTheory_Hk3_CayleyPhase_cayley_unitary_ring
-- name    : GlobalTheory.Hk3.CayleyPhase.cayley_unitary_ring
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:29:19.36929+00:00
-- url     : https://prove2.me/theorems/5e86ead4-f2e6-5402-9009-50ab4d147138
-- title:
--   Cayley Phase: cayley unitary ring
-- statement:
--   The Cayley Phase construction uses the cayley unitary ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CayleyTransformTrivialPhaseSkewHermitian.lean#L119-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CayleyTransformTrivialPhaseSkewHermitian.lean#L119-L138

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_c5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MulSelfEqOneIffOfLinearOrderedCommGroupWithZero
import Definitions.hex_74.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatrixLatticeIndexIntegralTranslationInvariance
import Definitions.hex_2a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CayleyTransformTrivialPhaseSkewHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.CayleyPhase
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.Hk3.CayleyPhase.cayley_unitary_ring {α : Type*} [Ring α] {J Z Zs Pi Qi Pis : α} (hZ : Zs * J = -(J * Z))
    (hP1 : Pi * (1 - Z) = 1) (hP2 : (1 - Z) * Pi = 1) (hQ1 : Qi * (1 + Z) = 1) (hQ2 : (1 + Z) * Qi = 1)
    (hPs : Pis * (1 - Zs) = 1) : (1 + Zs) * Pis * J * (Pi * (1 + Z)) = J := by sorry
