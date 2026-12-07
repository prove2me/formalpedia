-- Prove2me | Theorems.hex_87.hex_61.Thm_GlobalTheory_T_jacquetModule_maximalParabolic_principalSeriesTypeEigen
-- name    : GlobalTheory.T.jacquetModule_maximalParabolic_principalSeriesTypeEigen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:07:12.241483+00:00
-- url     : https://prove2.me/theorems/876118e3-3ac5-5b8d-baa0-251c65a3e6f0
-- title:
--   T: jacquet Module maximal Parabolic principal Series Type Eigen
-- statement:
--   The T construction uses the jacquet Module maximal Parabolic principal Series Type Eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JacquetModuleMaximalParabolicPrincipalSeriesTypeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JacquetModuleMaximalParabolicPrincipalSeriesTypeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_f9.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JacquetModuleMaximalParabolicPrincipalSeriesType
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_62.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JacquetModuleMaximalParabolicPrincipalSeriesTypeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.jacquetModule_maximalParabolic_principalSeriesTypeEigen : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r t : ℕ) (ψ : Fin (r + t) → kˣ →* ℂˣ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin (r + t)) k) V), IsSmooth π → (∀ i, IsSmoothChar (ψ i)) → Ordered ψ → Cut ψ r → ∀ v ∈ twKer π (unipRad k (two (stdSum (rfl : r + t = r + t)))) 1, IsEig π (grp ψ) (theta ψ) v → v = 0 := by sorry
