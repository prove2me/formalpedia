-- Prove2me | Theorems.hex_63.hex_7d.Thm_GlobalTheory_SatakeInv_relIndex_tinv_inv
-- name    : GlobalTheory.SatakeInv.relIndex_tinv_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:44:57.940196+00:00
-- url     : https://prove2.me/theorems/637d75dd-19ea-5197-a778-b8e512878d6c
-- title:
--   Satake Inv: rel Index tinv inv
-- statement:
--   The Satake Inv construction uses the rel Index tinv inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsUnitarySphericalSatakeMultisetMapInv.lean#L132-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsUnitarySphericalSatakeMultisetMapInv.lean#L132-L159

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
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] {r : ℕ}

theorem GlobalTheory.SatakeInv.relIndex_tinv_inv {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Finite (IsLocalRing.ResidueField O)] [Field K] [Algebra O K] [IsFractionRing O K] {r : ℕ}
    (g : GL (Fin r) K) (h1 : glMap g (std O K r).1 ≤ (std O K r).1)
    (h3 : IsLocalRing.maximalIdeal O • (std O K r).1 ≤ glMap g (std O K r).1) :
    (glMap (tinv g)⁻¹ (std O K r).1).toAddSubgroup.relIndex (std O K r).1.toAddSubgroup =
      (glMap g (std O K r).1).toAddSubgroup.relIndex (std O K r).1.toAddSubgroup := by sorry
