-- Prove2me | Theorems.hex_b5.hex_6d.Thm_GlobalTheory_CompanionTheory_ContractVolume_le_valuation_uniformizer
-- name    : GlobalTheory.CompanionTheory.ContractVolume.le_valuation_uniformizer
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:44:18.450126+00:00
-- url     : https://prove2.me/theorems/b56d6060-e4be-553e-9abf-d84f449bf6c1
-- title:
--   Contract Volume: le valuation uniformizer
-- statement:
--   The Contract Volume construction uses the le valuation uniformizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractingDoubleCosetVolumeBound.lean#L131-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractingDoubleCosetVolumeBound.lean#L131-L141

import Mathlib
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_b4.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasureImageDoubleCoset
import Definitions.hex_07.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasureImagePrincipalPosLtTop
import Definitions.hex_46.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockIndexMonotone
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_cb.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractingDoubleCosetVolumeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContractVolume
open ValuativeRel Matrix MeasureTheory GroundTheory.Automorphic.GLnLocal

theorem GlobalTheory.CompanionTheory.ContractVolume.le_valuation_uniformizer (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (x : k) (hx : valuation k x < 1) :
    valuation k x ≤ valuation k ((uniformizer k : 𝒪[k]) : k) := by sorry
