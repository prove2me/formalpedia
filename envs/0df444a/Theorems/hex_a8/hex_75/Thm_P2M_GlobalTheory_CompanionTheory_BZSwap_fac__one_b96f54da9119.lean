-- Prove2me | Theorems.hex_a8.hex_75.Thm_P2M_GlobalTheory_CompanionTheory_BZSwap_fac__one_b96f54da9119
-- name    : P2M_GlobalTheory_CompanionTheory_BZSwap_fac__one_b96f54da9119
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:16:22.364381+00:00
-- url     : https://prove2.me/theorems/a875677f-b56c-5189-a22a-264adc822d48
-- title:
--   P2 M Global Theory Companion Theory BZSwap fac  one b96f54da9119: P2 M Global Theory Companion Theory BZSwap fac  one b96f54da9119
-- statement:
--   The P2 M Global Theory Companion Theory BZSwap fac  one b96f54da9119 construction uses the P2 M Global Theory Companion Theory BZSwap fac  one b96f54da9119 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SwapProductSegments.lean#L139-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SwapProductSegments.lean#L139-L145

import Mathlib
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_09.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSubquotientParIndProductsFlattened
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MultiProdCompCongr
import Definitions.hex_98.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionProductBlockRenamingEquivStatement
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_e0.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SwapProductSegments
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZSwap
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {h N j M : ℕ} (hj : j + 1 < h) (x : Fin h → IrrGL k)

theorem P2M_GlobalTheory_CompanionTheory_BZSwap_fac__one_b96f54da9119 : (fac' hj x 1 : Fin 2 → IrrGL k) = ![x ⟨j + 1, hj⟩, x ⟨j, by omega⟩] := by sorry

alias «GlobalTheory».«CompanionTheory».«BZSwap».«fac'_one» := P2M_GlobalTheory_CompanionTheory_BZSwap_fac__one_b96f54da9119
