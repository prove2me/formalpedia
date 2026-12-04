-- Prove2me | Theorems.hex_8d.hex_15.Thm_GlobalTheory_CompanionTheory_SwapCent_twCent_swap
-- name    : GlobalTheory.CompanionTheory.SwapCent.twCent_swap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:54:56.141525+00:00
-- url     : https://prove2.me/theorems/8d15236f-62f4-5341-89f4-2d436fad5a8c
-- title:
--   Swap Cent: tw Cent swap
-- statement:
--   The Swap Cent construction uses the tw Cent swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SwapTwistedCentralizerDiagonal.lean#L8-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SwapTwistedCentralizerDiagonal.lean#L8-L27

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_63.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SwapTwistedCentralizerDiagonal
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapCent

theorem GlobalTheory.CompanionTheory.SwapCent.twCent_swap : ∀ (H : Type) [Group H] (N : H),
    twCent ((MulEquiv.prodComm : H × H ≃* H × H).toMonoidHom) (N, (1 : H)) =
      (twCent (MonoidHom.id H) N).map ((MonoidHom.id H).prod (MonoidHom.id H)) := by sorry
