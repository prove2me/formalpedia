-- Prove2me | Theorems.hex_b4.hex_ac.Thm_GlobalTheory_PsType_exists_uniformiser_max
-- name    : GlobalTheory.PsType.exists_uniformiser_max
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T20:46:44.524426+00:00
-- url     : https://prove2.me/theorems/b4acdeea-0eec-5b1c-bddd-54972258003f
-- title:
--   Ps Type: exists uniformiser max
-- statement:
--   The Ps Type construction uses the exists uniformiser max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JacquetModuleMaximalParabolicPrincipalSeriesType.lean#L18-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JacquetModuleMaximalParabolicPrincipalSeriesType.lean#L18-L35

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_6f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EigenvectorEqZeroOfMemTwistedSpanChainStatement
import Definitions.hex_c2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistedJacquetKernelMemTwistedSpanFiniteStageStatement
import Definitions.hex_45.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesCongruenceSubgroupSmoothCharacterStatement
import Definitions.hex_f8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsStripClearingUpperRightPrincipalSeriesCongStatement
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjBlockLowerMemPrincipalSeriesCongruenceStatement
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeNotIntertwineOutsideStatement
import Definitions.hex_bc.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactSubgroupSmoothCharacterDatumMonotoneStatement
import Definitions.hex_85.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesUnipotentStripPropertiesStatement
import Definitions.hex_59.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StripsExhaustParabolicUnipotentRadicalStatement
import Definitions.hex_09.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeCharacterMulStatement
import Definitions.hex_f9.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JacquetModuleMaximalParabolicPrincipalSeriesType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
open GlobalTheory GlobalTheory.PsType

theorem GlobalTheory.PsType.exists_uniformiser_max (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    ∃ ϖ : k, ϖ ≠ 0 ∧ valuation k ϖ < 1 ∧ ∀ x : k, valuation k x < 1 → valuation k x ≤ valuation k ϖ := by sorry
