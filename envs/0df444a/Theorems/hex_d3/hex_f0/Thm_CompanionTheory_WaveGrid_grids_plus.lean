-- Prove2me | Theorems.hex_d3.hex_f0.Thm_CompanionTheory_WaveGrid_grids_plus
-- name    : CompanionTheory.WaveGrid.grids_plus
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:51:26.049479+00:00
-- url     : https://prove2.me/theorems/d3f047ba-3fda-58cd-8362-b11610fab1bf
-- title:
--   Wave Grid: grids plus
-- statement:
--   The Wave Grid construction uses the grids plus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/GridsText.lean#L78-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/GridsText.lean#L78-L94

import Definitions.hex_43.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShiftAtRExistsEq
import Definitions.hex_b2.hex_ad.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_FourLeOfFive
import Definitions.hex_7f.hex_93.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_PStarTie
import Definitions.hex_1b.hex_d6.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_GridsText
import Theorems.hex_65.hex_67.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_up
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBPEq
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem CompanionTheory.WaveGrid.grids_plus {up up' : ℕ → ℝ} (q : KB.Pl (shP P up up') Wp Wq) (lam : Fin (2 * P.r + P.k + 1) → ℝ)
    (c g b : ℝ) (l n₀ : ℕ) (h : HypLam P.k P.r lam c g b) (hu : HypType P.k P.r lam P.u b)
    (hn₀ : n₀ = 30 * (P.r + 1) ^ 2 + 6) (hl1 : 1 ≤ l) (hlk : l < P.k)
    (hposition : (2 * n₀ + 1 : ℝ) ≤ P.u l - P.u (l + 1)) (e1 : up = P.u) (e2 : up' = uPlus P.u l n₀)
    (e3 : q.l0 = l + 1) :
    TBBx5.WaveGrid q (PStar lam c) (gridY (shP P up up') q.l0 (3 * (P.r + 1))) (gridΛ P b (3 * (P.r + 1))) 3
        (3 * (P.r + 1)) ∧
      TBBx5.LiftGrid q (PStar lam c) (gridY (shP P up up') q.l0 (3 * (P.r + 1))) (gridΛ P b (3 * (P.r + 1))) 3
        (3 * (P.r + 1)) := by sorry
