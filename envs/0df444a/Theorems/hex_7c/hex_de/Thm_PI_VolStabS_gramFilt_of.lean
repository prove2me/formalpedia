-- Prove2me | Theorems.hex_7c.hex_de.Thm_PI_VolStabS_gramFilt_of
-- name    : PI.VolStabS.gramFilt_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:35:20.840445+00:00
-- url     : https://prove2.me/theorems/7cde6cc0-722b-5917-ab40-be15ed28a55c
-- title:
--   Vol Stab S: gram Filt of
-- statement:
--   The Vol Stab S construction uses the gram Filt of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/ExistsUnifFv.lean#L66-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/ExistsUnifFv.lean#L66-L212

import Mathlib
import Definitions.hex_eb.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_EventuallySmulSub
import Definitions.hex_a6.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVCore
import Definitions.hex_1e.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVDxSt
import Definitions.hex_19.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfCo
import Definitions.hex_ed.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensFibV
import Definitions.hex_ed.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExistsUnifFv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain Topology Filter
open scoped TensorProduct

theorem PI.VolStabS.gramFilt_of (hDx : DxOpen) : GramFilt := by sorry
