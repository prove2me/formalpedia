-- Prove2me | Theorems.hex_75.hex_9d.Thm_PI_UnitaryGroupMassFormula_CntFormula_resCard_loc
-- name    : PI.UnitaryGroupMassFormula.CntFormula.resCard_loc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:55:48.308515+00:00
-- url     : https://prove2.me/theorems/759deaae-8283-52e0-b128-dea991c4baa8
-- title:
--   Cnt Formula: res Card loc
-- statement:
--   The Cnt Formula construction uses the res Card loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/ResidueFieldCard.lean#L10-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/ResidueFieldCard.lean#L10-L67

import Mathlib
import Definitions.hex_f8.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalModelsSplitCofinite
import Definitions.hex_27.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ResidueFieldCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups

theorem PI.UnitaryGroupMassFormula.CntFormula.resCard_loc {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)} (A : Loc.LocAt F E sig p) :
    Nat.card 𝓀[A.Fp] = p.asIdeal.absNorm := by sorry
