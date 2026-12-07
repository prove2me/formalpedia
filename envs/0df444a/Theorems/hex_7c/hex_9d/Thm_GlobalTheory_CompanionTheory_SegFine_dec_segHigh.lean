-- Prove2me | Theorems.hex_7c.hex_9d.Thm_GlobalTheory_CompanionTheory_SegFine_dec_segHigh
-- name    : GlobalTheory.CompanionTheory.SegFine.dec_segHigh
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:33:16.595538+00:00
-- url     : https://prove2.me/theorems/7c9df404-3701-5b9f-b448-a7f1e1e7c3bd
-- title:
--   Seg Fine: dec seg High
-- statement:
--   The Seg Fine construction uses the dec seg High property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FineJacquetSegmentInduction.lean#L124-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FineJacquetSegmentInduction.lean#L124-L134

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_65.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentTermInjectiveStatement
import Definitions.hex_ed.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityCuspidalProductStatement
import Definitions.hex_b6.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicitySubquotientLeStatement
import Definitions.hex_f8.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubquotientCuspidalPermutationStatement
import Definitions.hex_c9.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSegmentRepresentationStatement
import Definitions.hex_7f.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentRepSplitIntertwinerStatement
import Definitions.hex_d3.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrictAntiOfTwoExceptionsStatement
import Definitions.hex_aa.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeCuspidalPairLengthStatement
import Definitions.hex_ce.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_JacquetModuleFiniteLengthStatement
import Definitions.hex_5c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPos
import Definitions.hex_e0.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubquotientJacquetSegmentStatement
import Definitions.hex_55.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EquivOfMultiplicityOneUniqueFactorStatement
import Definitions.hex_c3.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FineJacquetSegmentInduction
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SegFine
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.SegFine.dec_segHigh (Δ : Segment k) (a : ℕ) (h1 : a < Δ.len) (j : Fin (segHigh Δ a h1).len) :
    dec (segHigh Δ a h1) j = Δ.first.nu ((a + (Δ.len - a - 1 - (j : ℕ)) : ℕ) : ℂ) := by sorry
