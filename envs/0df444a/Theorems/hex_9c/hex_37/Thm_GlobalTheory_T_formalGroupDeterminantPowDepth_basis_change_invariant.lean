-- Prove2me | Theorems.hex_9c.hex_37.Thm_GlobalTheory_T_formalGroupDeterminantPowDepth_basis_change_invariant
-- name    : GlobalTheory.T.formalGroupDeterminantPowDepth_basis_change_invariant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:06:58.625668+00:00
-- url     : https://prove2.me/theorems/9c37a569-d47a-59a4-b092-533b27a9ddfc
-- title:
--   T: formal Group Determinant Pow Depth basis change invariant
-- statement:
--   The T construction uses the formal Group Determinant Pow Depth basis change invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupDeterminantPowDepthBasisChangeInvariaStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupDeterminantPowDepthBasisChangeInvariaStatement.lean#L8-L9

import Mathlib
import Definitions.hex_c9.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDeterminantPowDepthBasisChangeInvaria
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_71.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDeterminantPowDepthBasisChangeInvariaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.formalGroupDeterminantPowDepth_basis_change_invariant : ∀ (C : Type) [Field C] [CharZero C] (v : AddValuation C (WithTop ℝ)) (i d c : ℕ) (G : LogFGL v d) (u : Fin i → Fin d → C) (g : Matrix (Fin i) (Fin i) C), v g.det = 0 → detDepth G (fun a => ∑ a', g a a' • u a') c = detDepth G u c := by sorry
