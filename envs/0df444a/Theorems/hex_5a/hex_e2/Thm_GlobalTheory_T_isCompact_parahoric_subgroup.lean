-- Prove2me | Theorems.hex_5a.hex_e2.Thm_GlobalTheory_T_isCompact_parahoric_subgroup
-- name    : GlobalTheory.T.isCompact_parahoric_subgroup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:51:55.944943+00:00
-- url     : https://prove2.me/theorems/5ae28780-dbcf-5ef7-aab9-f982dc5868cc
-- title:
--   T: is Compact parahoric subgroup
-- statement:
--   The T construction uses the is Compact parahoric subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactParahoricSubgroupStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactParahoricSubgroupStatement.lean#L6-L7

import Mathlib
import Definitions.hex_3f.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactParahoricSubgroup
import Definitions.hex_c9.hex_8a.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MetaplecticLowRank_LowC
import Definitions.hex_e7.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactParahoricSubgroupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.LowerBoundConstant GlobalTheory GlobalTheory.Published GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isCompact_parahoric_subgroup : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n s : ℕ) (d : Fin s → ℕ) (e : (Σ a, Fin (d a)) ≃ Fin n), IsCompact (Gx k e : Set (GL (Fin n) k)) := by sorry
