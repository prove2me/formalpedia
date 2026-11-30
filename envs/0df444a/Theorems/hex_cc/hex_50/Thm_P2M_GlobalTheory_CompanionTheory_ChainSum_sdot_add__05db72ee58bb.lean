-- Prove2me | Theorems.hex_cc.hex_50.Thm_P2M_GlobalTheory_CompanionTheory_ChainSum_sdot_add__05db72ee58bb
-- name    : P2M_GlobalTheory_CompanionTheory_ChainSum_sdot_add__05db72ee58bb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:08:16.356421+00:00
-- url     : https://prove2.me/theorems/cc5037c2-745a-5974-a874-9ed13e05ac94
-- title:
--   P2 M Global Theory Companion Theory Chain Sum sdot add  05db72ee58bb: P2 M Global Theory Companion Theory Chain Sum sdot add  05db72ee58bb
-- statement:
--   The P2 M Global Theory Companion Theory Chain Sum sdot add  05db72ee58bb construction uses the P2 M Global Theory Companion Theory Chain Sum sdot add  05db72ee58bb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightTranslation.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightTranslation.lean#L12-L14

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_e3.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightTranslation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChainSum

theorem P2M_GlobalTheory_CompanionTheory_ChainSum_sdot_add__05db72ee58bb {m : ℕ} (e : Fin m → SignType) (a b : Fin m → ℝ) :
    sdot e (a + b) = sdot e a + sdot e b := by sorry

alias «GlobalTheory».«CompanionTheory».«ChainSum».«sdot_add'» := P2M_GlobalTheory_CompanionTheory_ChainSum_sdot_add__05db72ee58bb
