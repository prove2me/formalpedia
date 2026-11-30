-- Prove2me | Theorems.hex_53.hex_8c.Thm_GlobalTheory_CompanionTheory_OneTermOrder_nabs_unifU_lt_one
-- name    : GlobalTheory.CompanionTheory.OneTermOrder.nabs_unifU_lt_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:39:28.475545+00:00
-- url     : https://prove2.me/theorems/538c6bc3-5593-5263-b916-07860f68415d
-- title:
--   One Term Order: nabs unif U lt one
-- statement:
--   The One Term Order construction uses the nabs unif U lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOrderedFormSingleRev.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOrderedFormSingleRev.lean#L9-L13

import Mathlib
import Definitions.hex_6b.hex_90.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_SatakeSocle_SocleOne
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_a3.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOrderedFormSingleRev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OneTermOrder

theorem GlobalTheory.CompanionTheory.OneTermOrder.nabs_unifU_lt_one (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] : nabs k (Zls.unifU k) < 1 := by sorry
