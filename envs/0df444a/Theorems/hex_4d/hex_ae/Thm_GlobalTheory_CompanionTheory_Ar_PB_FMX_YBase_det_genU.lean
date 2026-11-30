-- Prove2me | Theorems.hex_4d.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_YBase_det_genU
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FMX.YBase.det_genU
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:11:47.03593+00:00
-- url     : https://prove2.me/theorems/4daeefe5-f9f1-416b-8a78-a9fdaab32968
-- title:
--   YBase: det gen U
-- statement:
--   The YBase construction uses the det gen U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BasePartYvEqAlgebraMapXb.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BasePartYvEqAlgebraMapXb.lean#L11-L19

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_57.hex_54.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartYvEqAlgebraMapXb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.YBase

theorem GlobalTheory.CompanionTheory.Ar.PB.FMX.YBase.det_genU (Ω : Type) [Field Ω] {S : Type} (r : S → ℕ) (s : S) : (genU Ω r s).det = 1 := by sorry
