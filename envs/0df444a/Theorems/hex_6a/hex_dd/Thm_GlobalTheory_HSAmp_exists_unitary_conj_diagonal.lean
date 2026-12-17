-- Prove2me | Theorems.hex_6a.hex_dd.Thm_GlobalTheory_HSAmp_exists_unitary_conj_diagonal
-- name    : GlobalTheory.HSAmp.exists_unitary_conj_diagonal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:04:35.712344+00:00
-- url     : https://prove2.me/theorems/6adda5ca-2e53-58c9-8369-72a4bc0d0e67
-- title:
--   HSAmp: exists unitary conj diagonal
-- statement:
--   The HSAmp construction uses the exists unitary conj diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSimultaneousDiagonalisationPosDefHermitian.lean#L8-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSimultaneousDiagonalisationPosDefHermitian.lean#L8-L24

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSimultaneousDiagonalisationPosDefHermitian
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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

theorem GlobalTheory.HSAmp.exists_unitary_conj_diagonal {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) :
    ∃ U : Matrix ι ι ℂ, Uᴴ * U = 1 ∧
      Uᴴ * A * U = Matrix.diagonal fun i => (hA.eigenvalues i : ℂ) := by sorry
