-- Prove2me | Theorems.hex_c2.hex_78.Thm_GlobalTheory_SatakeInv_bijOn_dual
-- name    : GlobalTheory.SatakeInv.bijOn_dual
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:44:45.711988+00:00
-- url     : https://prove2.me/theorems/c278928b-7644-57c6-92f3-877e8907f079
-- title:
--   Satake Inv: bij On dual
-- statement:
--   The Satake Inv construction uses the bij On dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsUnitarySphericalSatakeMultisetMapInv.lean#L197-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsUnitarySphericalSatakeMultisetMapInv.lean#L197-L237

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

theorem GlobalTheory.SatakeInv.bijOn_dual [DecidableEq (GL (Fin r) K)] {k : ℕ} (hk : k ≤ r) (ϖ : O) (u : Kˣ)
    (hϖ : Irreducible ϖ) (hu : (u : K) = algebraMap O K ϖ) (s : Finset (GL (Fin r) K))
    (hs : Set.BijOn (fun g => glMap g (std O K r).1) s (Subtype.val '' subElem k (std O K r))) :
    Set.BijOn (fun g => glMap g (std O K r).1) (s.image fun g => scalGL u * tinv g)
      (Subtype.val '' subElem (r - k) (std O K r)) := by sorry
