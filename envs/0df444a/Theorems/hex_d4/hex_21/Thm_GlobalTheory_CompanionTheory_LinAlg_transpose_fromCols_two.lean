-- Prove2me | Theorems.hex_d4.hex_21.Thm_GlobalTheory_CompanionTheory_LinAlg_transpose_fromCols_two
-- name    : GlobalTheory.CompanionTheory.LinAlg.transpose_fromCols_two
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:03:09.88423+00:00
-- url     : https://prove2.me/theorems/d421ca99-cc90-5b3f-ae90-63bae2b32f79
-- title:
--   Lin Alg: transpose from Cols two
-- statement:
--   The Lin Alg construction uses the transpose from Cols two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwoBasesComparison.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwoBasesComparison.lean#L27-L30

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_68.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwoBasesComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LinAlg
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
variable {K : Type} [Field K] {n : ℕ}

theorem GlobalTheory.CompanionTheory.LinAlg.transpose_fromCols_two {ι κ : Type} (f : ι → Fin n → K) (g : κ → Fin n → K) :
    (fromCols (of f)ᵀ (of g)ᵀ)ᵀ = of (Sum.elim f g) := by sorry
