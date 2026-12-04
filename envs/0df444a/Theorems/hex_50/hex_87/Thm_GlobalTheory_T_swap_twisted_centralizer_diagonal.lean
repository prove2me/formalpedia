-- Prove2me | Theorems.hex_50.hex_87.Thm_GlobalTheory_T_swap_twisted_centralizer_diagonal
-- name    : GlobalTheory.T.swap_twisted_centralizer_diagonal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T19:24:35.879638+00:00
-- url     : https://prove2.me/theorems/5087a3cc-b9b1-5dbe-94cc-0a1ee967b7d0
-- title:
--   T: swap twisted centralizer diagonal
-- statement:
--   The T construction uses the swap twisted centralizer diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SwapTwistedCentralizerDiagonalStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SwapTwistedCentralizerDiagonalStatement.lean#L8-L9

import Mathlib
import Definitions.hex_63.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SwapTwistedCentralizerDiagonal
import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_86.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SwapTwistedCentralizerDiagonalStatement
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT PositivityTheory.Rg.BcB.G8.Fin
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.swap_twisted_centralizer_diagonal : ∀ (H : Type) [Group H] (N : H), twCent ((MulEquiv.prodComm : H × H ≃* H × H).toMonoidHom) (N, (1 : H)) = (twCent (MonoidHom.id H) N).map ((MonoidHom.id H).prod (MonoidHom.id H)) := by sorry
