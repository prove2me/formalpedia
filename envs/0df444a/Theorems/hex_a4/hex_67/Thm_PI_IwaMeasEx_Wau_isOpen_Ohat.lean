-- Prove2me | Theorems.hex_a4.hex_67.Thm_PI_IwaMeasEx_Wau_isOpen_Ohat
-- name    : PI.IwaMeasEx.Wau.isOpen_Ohat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:46:18.45884+00:00
-- url     : https://prove2.me/theorems/a4671867-83e3-42d9-a38b-716891e4ffa2
-- title:
--   Wau: is Open Ohat
-- statement:
--   The Wau construction uses the is Open Ohat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/T2SpaceFiniteAdeleRing.lean#L101-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/T2SpaceFiniteAdeleRing.lean#L101-L104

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

theorem PI.IwaMeasEx.Wau.isOpen_Ohat : IsOpen (Ohat F) := by sorry
