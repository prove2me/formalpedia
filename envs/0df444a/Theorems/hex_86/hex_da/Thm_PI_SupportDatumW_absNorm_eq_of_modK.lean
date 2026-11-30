-- Prove2me | Theorems.hex_86.hex_da.Thm_PI_SupportDatumW_absNorm_eq_of_modK
-- name    : PI.SupportDatumW.absNorm_eq_of_modK
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:50:26.087309+00:00
-- url     : https://prove2.me/theorems/86dabf9e-1887-5aef-b204-1304f96e4980
-- title:
--   Support Datum W: abs Norm eq of mod K
-- statement:
--   The Support Datum W construction uses the abs Norm eq of mod K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/Development.lean#L43-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/Development.lean#L43-L54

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

theorem PI.SupportDatumW.absNorm_eq_of_modK (D : Formalism.BasicNotions.D7)
    (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hM : ∀ p, (M p).OK)
    (x x' : D.host.E) (hx : x ≠ 0) (hx' : x' ≠ 0)
    (h : ∀ p, (M p).modK ((D.s.atP p).ιE x) = (M p).modK ((D.s.atP p).ιE x')) :
    |Algebra.norm ℚ x| = |Algebra.norm ℚ x'| := by sorry
