-- Prove2me | Theorems.hex_a9.hex_8f.Thm_PI_IwaMeasEx_Wau_isCompact_Ohat
-- name    : PI.IwaMeasEx.Wau.isCompact_Ohat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:44:33.504731+00:00
-- url     : https://prove2.me/theorems/a98f4063-c4e1-51ce-a439-4257e8c3263c
-- title:
--   Wau: is Compact Ohat
-- statement:
--   The Wau construction uses the is Compact Ohat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/T2SpaceFiniteAdeleRing.lean#L110-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/T2SpaceFiniteAdeleRing.lean#L110-L123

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
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Topology
variable {F : Type} [Field F] [NumberField F]

theorem PI.IwaMeasEx.Wau.isCompact_Ohat : IsCompact (Ohat F) := by sorry
