-- Prove2me | Theorems.hex_8d.hex_e3.Thm_Formalism_MainNotions_N_Ln34_framepf_mats
-- name    : Formalism.MainNotions.N.Ln34.framepf_mats
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:32:01.920252+00:00
-- url     : https://prove2.me/theorems/8de35370-ba7c-5508-83a6-e0839c480be4
-- title:
--   Ln34: framepf mats
-- statement:
--   The Ln34 construction uses the framepf mats property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfMat.lean#L29-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfMat.lean#L29-L130

import Definitions.hex_8e.hex_16.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrameAbs
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_fe.hex_6e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open PowerSeries DualFramesAlt.FrameAbs
variable {O : Type} [CommRing O] [IsDomain O] {d : ℕ}

theorem Formalism.MainNotions.N.Ln34.framepf_mats (c₀ : O) (hc : ∀ y : ℕ, 1 ≤ y → c₀ ^ y ≠ 1) (Fs : PowerSeries O)
    (hF : constantCoeff Fs = c₀) (R : Matrix (Fin d) (Fin d) (PowerSeries O)) (M : ℕ) (hM : 1 ≤ M)
    (aσ lσ : O) (hl : lσ = aσ * ∏ y ∈ Finset.Ico 1 M, (c₀ ^ y - 1)) :
    ∃ H H' : Matrix (Fin d) (Fin d) (PowerSeries O),
      (∃ K, H = C lσ • 1 + (X : PowerSeries O) • K) ∧
      (∃ K, (1 + (X : PowerSeries O) • R) * H.map (subst ((X : PowerSeries O) * Fs)) - H =
        (X : PowerSeries O) ^ M • K) ∧
      (∃ K, H' = C lσ • 1 + (X : PowerSeries O) • K) ∧
      (∃ K, H' * (1 + (X : PowerSeries O) • R) - H'.map (subst ((X : PowerSeries O) * Fs)) =
        (X : PowerSeries O) ^ M • K) ∧
      (∃ K, H' * H = C (lσ ^ 2) • 1 + (X : PowerSeries O) ^ M • K) ∧
      (∃ K, H * H' = C (lσ ^ 2) • 1 + (X : PowerSeries O) ^ M • K) := by sorry
