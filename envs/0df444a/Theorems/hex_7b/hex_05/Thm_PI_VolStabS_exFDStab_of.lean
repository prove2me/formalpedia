-- Prove2me | Theorems.hex_7b.hex_05.Thm_PI_VolStabS_exFDStab_of
-- name    : PI.VolStabS.exFDStab_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:40:56.522695+00:00
-- url     : https://prove2.me/theorems/7b0504b6-41f3-4e0c-bf8b-1d7f40007d41
-- title:
--   Vol Stab S: ex FDStab of
-- statement:
--   The Vol Stab S construction uses the ex FDStab of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/ExFDStab.lean#L19-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/ExFDStab.lean#L19-L36

import Mathlib
import Definitions.hex_7a.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_VolStabFromSWS
import Definitions.hex_1f.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_T2SpaceTensorProductFiniteExtension
import Definitions.hex_17.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_FundamentalDomainExists
import Definitions.hex_64.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExFDStab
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
open scoped TensorProduct

theorem PI.VolStabS.exFDStab_of (h1 : SCHA) (h2 : DiscHF) : ExFDStab := by sorry
