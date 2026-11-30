-- Prove2me | Theorems.hex_c3.hex_32.Thm_PI_IwaMeasEx_Wau_ohat_mul
-- name    : PI.IwaMeasEx.Wau.ohat_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:48:02.407903+00:00
-- url     : https://prove2.me/theorems/c332f134-2258-4c45-82d8-aa6189c0c5d1
-- title:
--   Wau: ohat mul
-- statement:
--   The Wau construction uses the ohat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/T2SpaceFiniteAdeleRing.lean#L285-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/T2SpaceFiniteAdeleRing.lean#L285-L288

import Definitions.hex_84.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwaStmt
import Definitions.hex_d4.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdeleRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Wau
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F]

theorem PI.IwaMeasEx.Wau.ohat_mul {a c : FiniteAdeleRing (𝓞 F) F} (ha : a ∈ Ohat F) (hc : c ∈ Ohat F) : a * c ∈ Ohat F := by sorry
