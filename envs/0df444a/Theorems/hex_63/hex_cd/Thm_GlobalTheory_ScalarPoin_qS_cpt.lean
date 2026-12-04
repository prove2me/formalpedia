-- Prove2me | Theorems.hex_63.hex_cd.Thm_GlobalTheory_ScalarPoin_qS_cpt
-- name    : GlobalTheory.ScalarPoin.qS_cpt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:23:09.103479+00:00
-- url     : https://prove2.me/theorems/63cd5492-501b-5f47-842b-152827fec81a
-- title:
--   Scalar Poin: q S cpt
-- statement:
--   The Scalar Poin construction uses the q S cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QSPow.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QSPow.lean#L22-L27

import Mathlib
import Definitions.hex_55.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KronHolPsiStatementHolds
import Definitions.hex_61.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfA
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QSPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ScalarPoin
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.ScalarPoin.qS_cpt (X : Data E r) {x0 : Frame X.Ψ r} (ho : IsOrth X x0) (k : ℕ) (z : ReciprocityTheory.L2DbarEstimates.V (nd X)) :
    qS X x0 k (cpt X x0 z) = 1 := by sorry
