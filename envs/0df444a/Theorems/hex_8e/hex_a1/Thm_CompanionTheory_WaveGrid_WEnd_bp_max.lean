-- Prove2me | Theorems.hex_8e.hex_a1.Thm_CompanionTheory_WaveGrid_WEnd_bp_max
-- name    : CompanionTheory.WaveGrid.WEnd.bp_max
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T22:02:46.664003+00:00
-- url     : https://prove2.me/theorems/8ea11462-2807-560a-8839-fac464394c1e
-- title:
--   WEnd: bp max
-- statement:
--   The WEnd construction uses the bp max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/PowFourLeRpowNineHalves.lean#L58-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/PowFourLeRpowNineHalves.lean#L58-L68

import Definitions.hex_07.hex_7d.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_CoefOfOfWsp
import Definitions.hex_25.hex_d7.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_PowFourLeRpowNineHalves
import Theorems.hex_77.hex_95.Thm_CompanionTheory_LimBd_Main_gap_of_box

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.WEnd
open MeasureTheory Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.QuantumDeterminants CompanionTheory.WaveGrid CompanionTheory.WaveGrid.SpanBall
open CompanionTheory.WaveGrid.Coef CompanionTheory.WaveGrid.WAt
open CompanionTheory.WaveGrid.MomL (mnr momL)
open CompanionTheory.LimBd.Main (ZuckT ZuckDualT Wsp Box gap_of_box)
open scoped ENNReal

theorem CompanionTheory.WaveGrid.WEnd.bp_max {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
    {p : KB.Pl P Wp Wq} {f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)} {b C C' : ℝ} {n₀ p₀ A : ℕ} (hb : 1 ≤ b) (hC : C ≤ C')
    (hA : 2 * p₀ + n₀ ≤ A) (h : TBB.ThmBpAt p f b C n₀ p₀) (γ : Formalism.FourierDecayAlt.C.LPt) (hγ : D.IsLocPt γ (P.r + 1))
    (hG : 0 < TBB.Gp p γ) : ENNReal.ofReal (TBB.Ew p (fun _ => 1) f (P.r + 1) [] γ) ≤
      ENNReal.ofReal (b ^ (C' * ((2 * P.r + 2 : ℕ) : ℝ) ^ 4) * max 1 (1 / TBB.Gp p γ) ^ A) * TBB.jN2 p f := by sorry
