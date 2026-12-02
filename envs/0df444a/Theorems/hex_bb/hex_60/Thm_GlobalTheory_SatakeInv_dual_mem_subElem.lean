-- Prove2me | Theorems.hex_bb.hex_60.Thm_GlobalTheory_SatakeInv_dual_mem_subElem
-- name    : GlobalTheory.SatakeInv.dual_mem_subElem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:44:46.032467+00:00
-- url     : https://prove2.me/theorems/bb6055e9-4941-57ee-8c77-f86cd30a53c2
-- title:
--   Satake Inv: dual mem sub Elem
-- statement:
--   The Satake Inv construction uses the dual mem sub Elem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsUnitarySphericalSatakeMultisetMapInv.lean#L163-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsUnitarySphericalSatakeMultisetMapInv.lean#L163-L195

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
variable [Finite (IsLocalRing.ResidueField O)]

theorem GlobalTheory.SatakeInv.dual_mem_subElem {k : ℕ} (hk : k ≤ r) (ϖ : O) (u : Kˣ) (hϖ : Irreducible ϖ)
    (hu : (u : K) = algebraMap O K ϖ) (g : GL (Fin r) K)
    (hg : g • std O K r ∈ subElem k (std O K r)) :
    (scalGL u * tinv g) • std O K r ∈ subElem (r - k) (std O K r) := by sorry
