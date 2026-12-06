-- Prove2me | Theorems.hex_7a.hex_f9.Thm_GlobalTheory_CompanionTheory_SatSplitAt_satSplit
-- name    : GlobalTheory.CompanionTheory.SatSplitAt.satSplit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:24:10.496728+00:00
-- url     : https://prove2.me/theorems/7af97dcb-22d0-55a2-b40e-68675ed8375a
-- title:
--   Sat Split At: sat Split
-- statement:
--   The Sat Split At construction uses the sat Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SatSplit.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SatSplit.lean#L13-L22

import Mathlib
import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Definitions.hex_62.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasSatakeOfIsSatVecGL
import Definitions.hex_54.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SatSplit
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatSplitAt

theorem GlobalTheory.CompanionTheory.SatSplitAt.satSplit : PositivityTheory.Rg.BcB.F.RS.SatSplit := by sorry
