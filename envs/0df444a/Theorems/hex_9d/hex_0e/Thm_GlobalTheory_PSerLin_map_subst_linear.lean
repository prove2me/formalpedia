-- Prove2me | Theorems.hex_9d.hex_0e.Thm_GlobalTheory_PSerLin_map_subst_linear
-- name    : GlobalTheory.PSerLin.map_subst_linear
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:10:25.104036+00:00
-- url     : https://prove2.me/theorems/9d0e5542-82f5-5d9a-b2df-b64d1172d050
-- title:
--   PSer Lin: map subst linear
-- statement:
--   The PSer Lin construction uses the map subst linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TaylorDirLinear.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TaylorDirLinear.lean#L11-L19

import Mathlib
import Definitions.hex_44.hex_de.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_IntegralJetsPairing
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_23.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorCoeffConjugateSeries
import Definitions.hex_02.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConstantCoeffDpolyOfAdditiveTaylorPts
import Definitions.hex_ad.hex_05.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TaylorDirLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.PSerLin

theorem GlobalTheory.PSerLin.map_subst_linear {σ κ R S : Type*} [Finite σ] [Fintype κ] [CommRing R] [CommRing S]
    (h : R →+* S) (c : σ → κ → R) (F : MvPowerSeries σ R) :
    MvPowerSeries.map h (MvPowerSeries.subst
      (fun k => ∑ x, MvPowerSeries.C (c k x) * (MvPowerSeries.X x : MvPowerSeries κ R)) F) =
    MvPowerSeries.subst
      (fun k => ∑ x, MvPowerSeries.C (h (c k x)) * (MvPowerSeries.X x : MvPowerSeries κ S))
      (MvPowerSeries.map h F) := by sorry
