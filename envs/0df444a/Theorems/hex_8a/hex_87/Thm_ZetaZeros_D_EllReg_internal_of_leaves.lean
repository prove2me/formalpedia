-- Prove2me | Theorems.hex_8a.hex_87.Thm_ZetaZeros_D_EllReg_internal_of_leaves
-- name    : ZetaZeros.D.EllReg.internal_of_leaves
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T11:13:45.528843+00:00
-- url     : https://prove2.me/theorems/8a87f23f-b4a5-4809-ad36-647dd42d20fc
-- title:
--   Ell Reg: internal of leaves
-- statement:
--   The Ell Reg construction uses the internal of leaves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/UnipotentAdelicQuotients/EllRegCut.lean#L78-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/UnipotentAdelicQuotients/EllRegCut.lean#L78-L87

import Definitions.hex_af.hex_22.Def_Formalism_UnipotentAdelicQuotients_EllReg
import Definitions.hex_2c.hex_a8.Def_Formalism_UnipotentAdelicQuotients_EllRegCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ZetaZeros ZetaZeros.D ZetaZeros.D.EllReg
open MeasureTheory Metric Filter Topology
open scoped ContDiff FourierTransform ENNReal
noncomputable section
variable {d : ℕ}

theorem ZetaZeros.D.EllReg.internal_of_leaves (hM : MomentsSmooth) (hBu : Bump) (hC : CutCont) (hL : LocalGlobal)
    (hB : BaseLevel) (hS : Step) : Internal := by sorry
