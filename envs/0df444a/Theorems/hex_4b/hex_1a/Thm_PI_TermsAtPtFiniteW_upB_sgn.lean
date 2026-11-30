-- Prove2me | Theorems.hex_4b.hex_1a.Thm_PI_TermsAtPtFiniteW_upB_sgn
-- name    : PI.TermsAtPtFiniteW.upB_sgn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:51:37.022133+00:00
-- url     : https://prove2.me/theorems/4b1ab406-dbaf-5dcd-a288-e408b03dee26
-- title:
--   Terms At Pt Finite W: up B sgn
-- statement:
--   The Terms At Pt Finite W construction uses the up B sgn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/ZhatRed.lean#L41-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/ZhatRed.lean#L41-L52

import Mathlib
import Definitions.hex_e5.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CarrierRow
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
import Definitions.hex_9a.hex_a9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TermAttrConst
import Definitions.hex_8e.hex_42.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TermCarrierStable
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_0c.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_ZhatRed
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.TermsAtPtFiniteW.upB_sgn (D : D7) (r : ℕ) (b1 b2 : ℕ) (B : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 D.host.E))
    (hB : UpB (((b1 * b2 : ℕ)) : 𝓞 D.host.E) B) :
    UpB ((b2 : ℕ) : 𝓞 D.host.E)
      ((sgnM r).map (Int.cast : ℤ → 𝓞 D.host.E) * B * (sgnM r).map (Int.cast : ℤ → 𝓞 D.host.E)) := by sorry
