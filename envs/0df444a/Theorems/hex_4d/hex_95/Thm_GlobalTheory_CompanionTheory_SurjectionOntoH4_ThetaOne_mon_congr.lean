-- Prove2me | Theorems.hex_4d.hex_95.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_ThetaOne_mon_congr
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.ThetaOne.mon_congr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:53:18.984948+00:00
-- url     : https://prove2.me/theorems/4d950247-0648-5b8e-9a5b-c45160923820
-- title:
--   Theta One: mon congr
-- statement:
--   The Theta One construction uses the mon congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartSingletonBaseChange.lean#L85-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartSingletonBaseChange.lean#L85-L88

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_e3.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ToConeSurjective
import Definitions.hex_78.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartSingletonBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.ThetaOne
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.ThetaOne.mon_congr {K : Type} [Field K] {n d : ℕ} {M : AddSubmonoid (Gam n d)} {g g' : Gam n d} (hg : g ∈ M) (hg' : g' ∈ M)
    (h : g = g') : mon K g hg = mon K g' hg' := by sorry
