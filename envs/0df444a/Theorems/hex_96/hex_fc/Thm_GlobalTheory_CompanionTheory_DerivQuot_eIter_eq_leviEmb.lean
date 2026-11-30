-- Prove2me | Theorems.hex_96.hex_fc.Thm_GlobalTheory_CompanionTheory_DerivQuot_eIter_eq_leviEmb
-- name    : GlobalTheory.CompanionTheory.DerivQuot.eIter_eq_leviEmb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:24:41.77494+00:00
-- url     : https://prove2.me/theorems/96fc6a6b-f609-58e1-b074-303924ddb8ed
-- title:
--   Deriv Quot: e Iter eq levi Emb
-- statement:
--   The Deriv Quot construction uses the e Iter eq levi Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeJacquetTwistedQuotient.lean#L55-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeJacquetTwistedQuotient.lean#L55-L104

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_1e.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhitKerLeComapMap
import Definitions.hex_0f.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZero
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Definitions.hex_f9.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionMirabolicTwistedKernel
import Definitions.hex_39.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeJacquetTwistedQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.CompanionTheory.BZNuPair
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DerivQuot
variable (k : Type) [Field k]

theorem GlobalTheory.CompanionTheory.DerivQuot.eIter_eq_leviEmb (n j : ℕ) (hd : ∑ a, (![n, j + 1] a) = n + j + 1) (g : GL (Fin n) k) :
    ((eIter k n j g : Mir k (n + j)) : GL (Fin (n + j + 1)) k) =
      leviEmb k (stdBlocks ![n, j + 1] hd) (firstEmb ![n, j + 1] g) := by sorry
