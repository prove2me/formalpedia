-- Prove2me | Theorems.hex_62.hex_79.Thm_PI_TermsAtPtFiniteW_fixedZhat_of
-- name    : PI.TermsAtPtFiniteW.fixedZhat_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:51:36.66022+00:00
-- url     : https://prove2.me/theorems/62790a2d-f893-5364-b68e-e7e67e4d11b9
-- title:
--   Terms At Pt Finite W: fixed Zhat of
-- statement:
--   The Terms At Pt Finite W construction uses the fixed Zhat of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/FixedZ.lean#L80-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/FixedZ.lean#L80-L278

import Mathlib
import Definitions.hex_2f.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_FixedRel
import Definitions.hex_d3.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_ZhatIntegralHolds
import Definitions.hex_c3.hex_db.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_SkewSolve
import Definitions.hex_d6.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_ResFin
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_de.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_TraceOneHolds
import Definitions.hex_c1.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_PositiveWeightHolds
import Definitions.hex_dc.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_ResFinAlt
import Definitions.hex_a9.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_FixedZ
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
open PI PI.TermsAtPtFiniteW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.TermsAtPtFiniteW.fixedZhat_of (hH : HeisOp) (hSk : SkewSolve) (hS : ShortFin) (hRD : RowsDep) (hRI : RightInv)
    (hFI : FInt) (hRF : ResFin) : FixedZhatFinite := by sorry
