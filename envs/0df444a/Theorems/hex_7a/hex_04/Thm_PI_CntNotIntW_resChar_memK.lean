-- Prove2me | Theorems.hex_7a.hex_04.Thm_PI_CntNotIntW_resChar_memK
-- name    : PI.CntNotIntW.resChar_memK
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:40:50.575948+00:00
-- url     : https://prove2.me/theorems/7a048912-2418-5dfa-af3c-57d19fef243b
-- title:
--   Cnt Not Int W: res Char mem K
-- statement:
--   The Cnt Not Int W construction uses the res Char mem K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/DApprox.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/DApprox.lean#L14-L17

import Mathlib
import Definitions.hex_74.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_LGDefs
import Definitions.hex_17.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_TraceOfKer
import Definitions.hex_7c.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_DSurjDef
import Definitions.hex_7c.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_DApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CntNotIntW
open NumberField IsDedekindDomain Formalism.MainNotions.S
open Classical ValuativeRel
open scoped TensorProduct

theorem PI.CntNotIntW.resChar_memK {K : Type} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K)) :
    ((Loc.resChar p : ℕ) : 𝓞 K) ∈ p.asIdeal := by sorry
