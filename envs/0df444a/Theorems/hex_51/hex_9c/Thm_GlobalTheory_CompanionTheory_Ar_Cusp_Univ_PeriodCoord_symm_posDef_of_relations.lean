-- Prove2me | Theorems.hex_51.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Univ_PeriodCoord_symm_posDef_of_relations
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.Univ.PeriodCoord.symm_posDef_of_relations
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T17:30:51.316153+00:00
-- url     : https://prove2.me/theorems/519cfd10-3971-58a7-889e-ba80966a9370
-- title:
--   Period Coord: symm pos Def of relations
-- statement:
--   The Period Coord construction uses the symm pos Def of relations property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SiegelNormalFormOfHermitian.lean#L113-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SiegelNormalFormOfHermitian.lean#L113-L171

import Mathlib
import Definitions.hex_48.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BigZe
import Definitions.hex_57.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SiegelNormalFormOfHermitian
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.Cusp.Univ
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Univ GlobalTheory.CompanionTheory.Ar.Cusp.Univ.PeriodCoord
variable {I : Type} [Fintype I] [DecidableEq I]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.Univ.PeriodCoord.symm_posDef_of_relations (G Z : Matrix I I ℂ) (hG : G.PosDef)
    (e1 : G - 1 = (Zᵀ * G * Z.map star).map star)
    (e2 : -(G * Z.map star) = (-(Zᵀ * G)).map star) :
    Zᵀ = Z ∧ (1 - Zᴴ * Z).PosDef := by sorry
