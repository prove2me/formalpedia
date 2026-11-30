-- Prove2me | Theorems.hex_4d.hex_72.Thm_PositivityTheory_RgFd_hsOp_op_mul
-- name    : PositivityTheory.RgFd.hsOp_op_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:59:58.472149+00:00
-- url     : https://prove2.me/theorems/4d72b394-f858-5ec6-95d4-673c4c8d287f
-- title:
--   Rg Fd: hs Op op mul
-- statement:
--   The Rg Fd construction uses the hs Op op mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/FormalDegree/FormalDegreeHilbert/PositiveDefiniteConjugates/HsOpOpMul.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/FormalDegree/FormalDegreeHilbert/PositiveDefiniteConjugates/HsOpOpMul.lean#L21-L25

import Definitions.hex_ab.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_HlamStable
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Definitions.hex_8b.hex_f6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_SumNormAdjointSqEqHsOp
import Definitions.hex_6a.hex_e1.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_PositiveDefiniteConjugates_HsOpOpMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open PositivityTheory PositivityTheory.RgFd
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem PositivityTheory.RgFd.hsOp_op_mul {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ) (k : KG ε) (A : T.V →L[ℂ] T.V) :
    hsOp (T.op k * A) = hsOp A := by sorry
