-- Prove2me | Theorems.hex_a0.hex_8c.Thm_PI_SupportDatumW_bbtop_ne
-- name    : PI.SupportDatumW.bbtop_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:52:30.441928+00:00
-- url     : https://prove2.me/theorems/a08cf496-eabb-5b8b-86c6-e4f797e3f2c7
-- title:
--   Support Datum W: bbtop ne
-- statement:
--   The Support Datum W construction uses the bbtop ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/ModKUnitMul.lean#L63-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/ModKUnitMul.lean#L63-L74

import Mathlib
import Definitions.hex_aa.hex_e4.Def_Formalism_PeriodIntegrals_SupportParts
import Definitions.hex_8b.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_ModKUnitMul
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

theorem PI.SupportDatumW.bbtop_ne {D : Formalism.BasicNotions.D7} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
    {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} {T T' : ℕ} {p : PlF D}
    {w : Point D.host.E (D.R.rS + 1)} {c : Option ((M p).Cls D.R.rS)}
    (h : BBtop M δ T T' p w c ≠ 0) :
    ∃ a cl, modPt δ T T' p w = some a ∧ c = some cl ∧ (M p).BB a cl ≠ 0 := by sorry
