-- Prove2me | Theorems.hex_d9.hex_37.Thm_CompanionTheory_WaveGrid_waveGrid_of_sep
-- name    : CompanionTheory.WaveGrid.waveGrid_of_sep
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:34:05.636154+00:00
-- url     : https://prove2.me/theorems/d937fad2-d16e-5d3a-9da8-a6d499816229
-- title:
--   Wave Grid: wave Grid of sep
-- statement:
--   The Wave Grid construction uses the wave Grid of sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/Bridge.lean#L120-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/Bridge.lean#L120-L131

import Definitions.hex_bc.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OnePointBasisFundamentalDomainVolume
import Definitions.hex_58.hex_a1.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_InterlacingGrids_FreeFamily
import Definitions.hex_58.hex_15.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_InterlacingGrids_LagSum
import Definitions.hex_af.hex_e1.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_InterlacingGrids_GridSum
import Definitions.hex_ff.hex_9d.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Finset
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem CompanionTheory.WaveGrid.waveGrid_of_sep (p : KB.Pl P Wp Wq) (nn : ℝ → ℝ) (Y : Finset ℝ) (B : ℝ) (K N : ℕ) (hB : 0 ≤ B)
    (hcut : ∀ y ∈ Y, I.OnCut P.u P.u' p.l0 y ∧ I.OnCut P.u P.u' p.l0 (y + 1))
    (hsep : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → 5 ≤ |y - y'|)
    (hcard : N - K + K * (2 * P.r + 1) ≤ Y.card) (hq : FreeBound p nn Y B K N) :
    TBBx5.WaveGrid p nn Y B K N := by sorry
