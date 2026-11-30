-- Prove2me | Theorems.hex_a0.hex_bb.Thm_GlobalTheory_CompanionTheory_LapSec_strong
-- name    : GlobalTheory.CompanionTheory.LapSec.strong
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:54:33.450559+00:00
-- url     : https://prove2.me/theorems/a0bbaa30-64ad-5339-90f3-4fe6af08604b
-- title:
--   Lap Sec: strong
-- statement:
--   The Lap Sec construction uses the strong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LaplacianPowerCasimirBound.lean#L103-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LaplacianPowerCasimirBound.lean#L103-L160

import Mathlib
import Definitions.hex_f0.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_CalcSteps
import Definitions.hex_f5.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lap
import Definitions.hex_df.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevOperatorFacts
import Definitions.hex_ad.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionNormBound
import Definitions.hex_40.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LaplacianPowerCasimirBound
import Theorems.hex_d9.hex_f6.Thm_GlobalTheory_CompanionTheory_SobOpsPf_Om_smooth
import Theorems.hex_0e.hex_cb.Thm_GlobalTheory_CompanionTheory_SobOpsPf_Rw_add
import Theorems.hex_bc.hex_33.Thm_GlobalTheory_CompanionTheory_SobOpsPf_Rw_post
import Theorems.hex_7d.hex_78.Thm_GlobalTheory_CompanionTheory_SobOpsPf_sob_Om
import Theorems.hex_5d.hex_ed.Thm_GlobalTheory_CompanionTheory_SobOpsPf_sob_bs
import Theorems.hex_5b.hex_50.Thm_GlobalTheory_CompanionTheory_SobOpsPf_sob_congr
import Theorems.hex_e5.hex_c4.Thm_GlobalTheory_CompanionTheory_SobOpsPf_sob_post
import Theorems.hex_b7.hex_6b.Thm_GlobalTheory_CompanionTheory_SobOpsPf_sob_smul
import Theorems.hex_50.hex_de.Thm_GlobalTheory_CompanionTheory_SobOpsPf_sob_sum
import Theorems.hex_9a.hex_b9.Thm_GlobalTheory_CompanionTheory_SobSecK_Rw_congr
import Theorems.hex_91.hex_52.Thm_GlobalTheory_CompanionTheory_SobSecK_Rw_smooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty ENNReal
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LapSec
open GlobalTheory.CompanionTheory.FcSmooth (Lap)
open GlobalTheory.CompanionTheory.SobSecK (Rw_congr Rw_smooth)
open GlobalTheory.CompanionTheory.SobOpsPf (Rw_add Rw_post sob_congr sob_smul sob_sum sob_bs sob_Om sob_post Om_smooth)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.LapSec.strong [MeasurableSpace (G n)] (μ : Measure (G n)) (E : KMod n) (Q : E.V →L[ℂ] E.V) (hR : RCalc)
    (hL : ∀ f ∈ CE E, ∀ g ∈ GLs n, Lap f g = -Om f g + Q (f g)) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Mat n → E.V, Sob μ f → IsSec E f → ∀ B : E.V →L[ℂ] E.V,
      ‖cls μ (Lap^[j] fun y => B (f y))‖ ≤ C * ‖B‖ * ∑ i ∈ range (j + 1), ‖cls μ (Om^[i] f)‖ := by sorry
