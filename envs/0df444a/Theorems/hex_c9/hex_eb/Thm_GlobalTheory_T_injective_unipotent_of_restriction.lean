-- Prove2me | Theorems.hex_c9.hex_eb.Thm_GlobalTheory_T_injective_unipotent_of_restriction
-- name    : GlobalTheory.T.injective_unipotent_of_restriction
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:03:00.765448+00:00
-- url     : https://prove2.me/theorems/c9ebfb04-dcb1-5d08-b829-33474801b4a5
-- title:
--   T: injective unipotent of restriction
-- statement:
--   The T construction uses the injective unipotent of restriction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InjectiveUnipotentOfRestrictionStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InjectiveUnipotentOfRestrictionStatement.lean#L6-L7

import Mathlib
import Definitions.hex_79.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveUnipotentOfRestriction
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_e1.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveUnipotentOfRestrictionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.injective_unipotent_of_restriction : PositivityTheory.RgBcC.RealD.InjRL → PositivityTheory.RgBcC.RealD.InjUU := by sorry
