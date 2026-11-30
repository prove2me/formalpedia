-- Prove2me | Theorems.hex_89.hex_dc.Thm_GlobalTheory_T_smooth_psi_minus
-- name    : GlobalTheory.T.smooth_psi_minus
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:13:33.624247+00:00
-- url     : https://prove2.me/theorems/89dc0fe7-9162-5f6a-aa90-b561921badfc
-- title:
--   T: smooth psi minus
-- statement:
--   The T construction uses the smooth psi minus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothPsiMinusStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothPsiMinusStatement.lean#L6-L7

import Mathlib
import Definitions.hex_70.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPsiMinus
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_29.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPsiMinusStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.BZMir.Fun
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.smooth_psi_minus : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.BZMir.Fun.SmPsiMinus k := by sorry
