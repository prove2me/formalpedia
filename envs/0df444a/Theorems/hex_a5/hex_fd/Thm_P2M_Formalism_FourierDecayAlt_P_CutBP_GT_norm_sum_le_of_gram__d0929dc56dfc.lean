-- Prove2me | Theorems.hex_a5.hex_fd.Thm_P2M_Formalism_FourierDecayAlt_P_CutBP_GT_norm_sum_le_of_gram__d0929dc56dfc
-- name    : P2M_Formalism_FourierDecayAlt_P_CutBP_GT_norm_sum_le_of_gram__d0929dc56dfc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:54:57.819675+00:00
-- url     : https://prove2.me/theorems/a5fd8669-1090-5bae-9151-cf363ed0d914
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut BP GT norm sum le of gram  d0929dc56dfc: P2 M Formalism Fourier Decay Alt P Cut BP GT norm sum le of gram  d0929dc56dfc
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut BP GT norm sum le of gram  d0929dc56dfc construction uses the P2 M Formalism Fourier Decay Alt P Cut BP GT norm sum le of gram  d0929dc56dfc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermTopD.lean#L14-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermTopD.lean#L14-L55

import Definitions.hex_b0.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopVec
import Definitions.hex_f6.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSumLeOfGram
import Definitions.hex_5e.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneSubPowLe
import Definitions.hex_61.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopD
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.GT
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical

theorem P2M_Formalism_FourierDecayAlt_P_CutBP_GT_norm_sum_le_of_gram__d0929dc56dfc {ι κ I : Type} [Fintype I] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] (v : ι → H) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (Y : I → ι → W) (J : Finset κ) (P : κ → ι)
    (hk : ∀ j ∈ J, ∀ l ∈ J, ⟪v (P j), v (P l)⟫_ℂ = ∑ i, (c i : ℂ) * ⟪Y i (P j), Y i (P l)⟫_ℂ) (a : κ → ℂ) :
    ‖∑ j ∈ J, a j • v (P j)‖ ≤ ∑ i, √(c i) * ‖∑ j ∈ J, a j • Y i (P j)‖ := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutBP».«GT».«norm_sum_le_of_gram'» := P2M_Formalism_FourierDecayAlt_P_CutBP_GT_norm_sum_le_of_gram__d0929dc56dfc
