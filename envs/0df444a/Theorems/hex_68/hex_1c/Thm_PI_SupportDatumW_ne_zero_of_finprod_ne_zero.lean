-- Prove2me | Theorems.hex_68.hex_1c.Thm_PI_SupportDatumW_ne_zero_of_finprod_ne_zero
-- name    : PI.SupportDatumW.ne_zero_of_finprod_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:50:24.736171+00:00
-- url     : https://prove2.me/theorems/681cafbb-d47a-55d2-91da-f5ca8b8403a1
-- title:
--   Support Datum W: ne zero of finprod ne zero
-- statement:
--   The Support Datum W construction uses the ne zero of finprod ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/Development.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/Development.lean#L27-L35

import Mathlib
import Definitions.hex_aa.hex_e4.Def_Formalism_PeriodIntegrals_SupportParts
import Definitions.hex_4f.hex_55.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocProdFormula
import Definitions.hex_e6.hex_0a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SupportDatumW
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.SupportDatumW.ne_zero_of_finprod_ne_zero {α : Type*} (f : α → ℂ) (hf : (Function.mulSupport f).Finite)
    (h : ∏ᶠ a, f a ≠ 0) (a : α) : f a ≠ 0 := by sorry
