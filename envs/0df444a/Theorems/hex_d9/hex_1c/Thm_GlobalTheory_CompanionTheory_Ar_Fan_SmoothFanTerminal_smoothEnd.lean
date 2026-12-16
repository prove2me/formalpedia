-- Prove2me | Theorems.hex_d9.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_Fan_SmoothFanTerminal_smoothEnd
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.SmoothFanTerminal.smoothEnd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:01:26.989867+00:00
-- url     : https://prove2.me/theorems/d91cab6c-aedc-5ca7-b586-1ddf788a6252
-- title:
--   Smooth Fan Terminal: smooth End
-- statement:
--   The Smooth Fan Terminal construction uses the smooth End property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/SmoothOfMaxMultiplicityLeOne.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/SmoothOfMaxMultiplicityLeOne.lean#L10-L11

import Mathlib
import Definitions.hex_02.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAdmissibleFanOfCellMultOneCMField
import Definitions.hex_b5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotIsPrimZero
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_1a.hex_80.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_SmoothOfMaxMultiplicityLeOne
import Theorems.hex_83.hex_21.Thm_GlobalTheory_PolFan_smoothEnd
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.SmoothFanTerminal

theorem GlobalTheory.CompanionTheory.Ar.Fan.SmoothFanTerminal.smoothEnd : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O), CMOrd O bar → ∀ (q : ℕ) (φ lab : InvFun O), (∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Dominates bar X) → IsPolyFan bar q φ → SimpLab bar q φ lab → maxMult bar q φ ≤ 1 → IsPolFan bar q φ ∧ NoSelfInt bar q φ := by sorry
