-- Prove2me | Theorems.hex_a4.hex_f1.Thm_GlobalTheory_CompanionTheory_Ar_Fan_RoundBelowMaxMultiplicity_exists_round_lt_maxMult
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.RoundBelowMaxMultiplicity.exists_round_lt_maxMult
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:41:56.059739+00:00
-- url     : https://prove2.me/theorems/a4f16e88-ab6f-5b08-b7ca-b249a1dca123
-- title:
--   Round Below Max Multiplicity: exists round lt max Mult
-- statement:
--   The Round Below Max Multiplicity construction uses the exists round lt max Mult property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsFanLowerMaxMultiplicity.lean#L14-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsFanLowerMaxMultiplicity.lean#L14-L41

import Mathlib
import Definitions.hex_f5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionLowersMaxCellMultiplicity
import Definitions.hex_b5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotIsPrimZero
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_20.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_MultipleCellsAmongPolyhedralFanStatement
import Definitions.hex_31.hex_3c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarSubdivisionDropsMultCellsStatement
import Definitions.hex_d5.hex_6b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsFanLowerMaxMultiplicity
import Theorems.hex_44.hex_d4.Thm_GlobalTheory_PolFan_exists_round_lt_maxMult
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.RoundBelowMaxMultiplicity

theorem GlobalTheory.CompanionTheory.Ar.Fan.RoundBelowMaxMultiplicity.exists_round_lt_maxMult : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O]
    (bar : O → O) (w0 : O), CMOrd O bar → ∀ (q : ℕ) (φ lab : InvFun O),
    (∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Dominates bar X) →
    IsPolyFan bar q φ → IsTwG w0 φ → IsTwG w0 lab → SimpLab bar q φ lab → maxMult bar q φ < ⊤ →
    2 ≤ maxMult bar q φ → ∃ φ' lab' : InvFun O, IsPolyFan bar q φ' ∧ IsTwG w0 φ' ∧ IsTwG w0 lab' ∧
      SimpLab bar q φ' lab' ∧ Subordinate bar q φ' φ ∧ maxMult bar q φ' < maxMult bar q φ := by sorry
