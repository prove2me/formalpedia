-- Prove2me | Theorems.hex_88.hex_b7.Thm_GlobalTheory_CompanionTheory_WaveWords_zOp_mem_CE
-- name    : GlobalTheory.CompanionTheory.WaveWords.zOp_mem_CE
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:47:01.487584+00:00
-- url     : https://prove2.me/theorems/88b79008-2bc5-420e-b650-b3df3883f973
-- title:
--   Wave Words: z Op mem CE
-- statement:
--   The Wave Words construction uses the z Op mem CE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZOpMemCE.lean#L134-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZOpMemCE.lean#L134-L138

import Mathlib
import Definitions.hex_c5.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_GelfandEvenSmoothness_GelfEven
import Definitions.hex_fb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZOpMemCE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveWords
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open PositivityTheory.RgBcC.Mult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.WaveWords.zOp_mem_CE (hR : RCalc) (E : KMod n) (w : List (Bool × ℕ)) {f : Mat n → E.V}
    (hf : f ∈ CE E) : zOp w f ∈ CE E := by sorry
