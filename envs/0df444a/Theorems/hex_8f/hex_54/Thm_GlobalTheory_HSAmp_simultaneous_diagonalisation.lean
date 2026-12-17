-- Prove2me | Theorems.hex_8f.hex_54.Thm_GlobalTheory_HSAmp_simultaneous_diagonalisation
-- name    : GlobalTheory.HSAmp.simultaneous_diagonalisation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:12:07.762471+00:00
-- url     : https://prove2.me/theorems/8f54105e-1310-5f9e-aaca-2077c8a4ec32
-- title:
--   HSAmp: simultaneous diagonalisation
-- statement:
--   The HSAmp construction uses the simultaneous diagonalisation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSimultaneousDiagonalisationPosDefHermitian.lean#L26-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSimultaneousDiagonalisationPosDefHermitian.lean#L26-L63

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSimultaneousDiagonalisationPosDefHermitian
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.HSAmp
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.HSAmp

theorem GlobalTheory.HSAmp.simultaneous_diagonalisation :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G G' : Matrix ι ι ℂ), G.PosDef → G'.IsHermitian →
      ∃ (T : Matrix ι ι ℂ) (d : ι → ℝ), IsUnit T.det ∧ Tᴴ * G * T = 1 ∧
        Tᴴ * G' * T = Matrix.diagonal fun i => (d i : ℂ) := by sorry
