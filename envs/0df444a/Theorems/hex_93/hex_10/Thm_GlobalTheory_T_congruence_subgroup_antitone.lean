-- Prove2me | Theorems.hex_93.hex_10.Thm_GlobalTheory_T_congruence_subgroup_antitone
-- name    : GlobalTheory.T.congruence_subgroup_antitone
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:43:45.981147+00:00
-- url     : https://prove2.me/theorems/9310fa11-abff-51a1-8c88-e4bd31678156
-- title:
--   T: congruence subgroup antitone
-- statement:
--   The T construction uses the congruence subgroup antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongruenceSubgroupAntitoneStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongruenceSubgroupAntitoneStatement.lean#L8-L9

import Mathlib
import Definitions.hex_71.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupAntitone
import Definitions.hex_10.hex_bb.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CentredSegments_IrreducibleUnif
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_d7.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupAntitoneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult ValuativeRel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.congruence_subgroup_antitone : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (N m m' : ℕ), m ≤ m' → Zls.Km k N m' ≤ Zls.Km k N m := by sorry
