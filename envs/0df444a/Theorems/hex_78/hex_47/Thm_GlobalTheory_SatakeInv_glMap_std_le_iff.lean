-- Prove2me | Theorems.hex_78.hex_47.Thm_GlobalTheory_SatakeInv_glMap_std_le_iff
-- name    : GlobalTheory.SatakeInv.glMap_std_le_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:49:59.847063+00:00
-- url     : https://prove2.me/theorems/784769cd-3343-4352-9881-debb4a192ff1
-- title:
--   Satake Inv: gl Map std le iff
-- statement:
--   The Satake Inv construction uses the gl Map std le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsUnitarySphericalSatakeMultisetMapInv.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsUnitarySphericalSatakeMultisetMapInv.lean#L31-L38

import Mathlib
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RpowNegLeNormOfComponent
import Definitions.hex_51.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EsymmInvMulEsymmCard
import Definitions.hex_e6.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RelIndexGlMapStandardLatticeOfIntegralStatement
import Definitions.hex_dd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardQuotMatrixRangeDvrEqResiduePowCorankStatement
import Definitions.hex_16.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsUnitarySphericalSatakeMultisetMapInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SatakeInv
open GlobalTheory.LatHecke GlobalTheory.RowSatakeBound Matrix

theorem GlobalTheory.SatakeInv.glMap_std_le_iff (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] (r : ℕ) (g : GL (Fin r) K) :
    glMap g (std O K r).1 ≤ (std O K r).1 ↔ ∀ i j, (g : Matrix (Fin r) (Fin r) K) i j ∈ (algebraMap O K).range := by sorry
