-- Prove2me | Theorems.hex_ce.hex_20.Thm_PI_TermsAtPtFiniteW_FrameW_norm_mem_ddS
-- name    : PI.TermsAtPtFiniteW.FrameW.norm_mem_ddS
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:57:37.898425+00:00
-- url     : https://prove2.me/theorems/ce20f277-7ee5-579a-a4e6-60b73c38630a
-- title:
--   Frame W: norm mem dd S
-- statement:
--   The Frame W construction uses the norm mem dd S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/FrameOp.lean#L80-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/FrameOp.lean#L80-L87

import Mathlib
import Definitions.hex_11.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_FrameL
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_de.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_TraceOneHolds
import Definitions.hex_94.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_FrameOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermsAtPtFiniteW PI.TermsAtPtFiniteW.FrameW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.TermsAtPtFiniteW.HeisW
  PI.TermsAtPtFiniteW.LeviW
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.TermsAtPtFiniteW.FrameW.norm_mem_ddS (D : D7) :
    ((Ideal.absNorm (differentIdeal ℤ (𝓞 D.host.F)) : ℕ) : D.host.E) ∈ ddS D := by sorry
