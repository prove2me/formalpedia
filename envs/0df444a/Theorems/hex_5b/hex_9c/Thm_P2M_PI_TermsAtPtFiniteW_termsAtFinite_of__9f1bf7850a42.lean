-- Prove2me | Theorems.hex_5b.hex_9c.Thm_P2M_PI_TermsAtPtFiniteW_termsAtFinite_of__9f1bf7850a42
-- name    : P2M_PI_TermsAtPtFiniteW_termsAtFinite_of__9f1bf7850a42
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:26:34.844132+00:00
-- url     : https://prove2.me/theorems/5b9c7feb-521e-5896-9bab-78c729dfad8c
-- title:
--   P2 M PI Terms At Pt Finite W terms At Finite of  9f1bf7850a42: P2 M PI Terms At Pt Finite W terms At Finite of  9f1bf7850a42
-- statement:
--   The P2 M PI Terms At Pt Finite W terms At Finite of  9f1bf7850a42 construction uses the P2 M PI Terms At Pt Finite W terms At Finite of  9f1bf7850a42 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/TermsAtFiniteOf.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/TermsAtFiniteOf.lean#L16-L20

import Mathlib
import Definitions.hex_a3.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_Development
import Definitions.hex_61.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_TermsAtFiniteOf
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

theorem P2M_PI_TermsAtPtFiniteW_termsAtFinite_of__9f1bf7850a42 (hR : ZhatReduce) (hF : FixedZhatFinite) (D : D7) (u u' : D.what₂.Word)
    (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (Λ : Submodule (𝓞 D.host.E) (VS D).V)
    (hΛ : IsRowLat D F0 Λ) (w : Point D.host.E (D.R.rS + 1)) :
    {t : TermsOf D u' F0 Λ | AtPt Λ (lf D F0) (PD D Λ (lf D F0) u') t w}.Finite := by sorry

alias «PI».«TermsAtPtFiniteW».«termsAtFinite_of'» := P2M_PI_TermsAtPtFiniteW_termsAtFinite_of__9f1bf7850a42
