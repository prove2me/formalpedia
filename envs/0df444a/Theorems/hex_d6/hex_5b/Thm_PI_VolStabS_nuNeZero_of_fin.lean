-- Prove2me | Theorems.hex_d6.hex_5b.Thm_PI_VolStabS_nuNeZero_of_fin
-- name    : PI.VolStabS.nuNeZero_of_fin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:02:36.454761+00:00
-- url     : https://prove2.me/theorems/d65b600d-1791-5b9e-9e73-84f4c57245b7
-- title:
--   Vol Stab S: nu Ne Zero of fin
-- statement:
--   The Vol Stab S construction uses the nu Ne Zero of fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/NuNePos.lean#L127-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/NuNePos.lean#L127-L129

import Mathlib
import Definitions.hex_c3.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_UnfoldMain
import Definitions.hex_6b.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_NuNeSt
import Definitions.hex_1a.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExStabNu
import Definitions.hex_b5.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_PosNear
import Definitions.hex_2b.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_NuNePos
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW Set
open scoped TensorProduct ENNReal Pointwise

theorem PI.VolStabS.nuNeZero_of_fin (hFin : ThetaFin) (hS : SWeqOm) (hW : Witt) (hI : InvInv) (hMO : MeasOrb)
    (hMG : MeasGrp) (hTN : TestNear) : NuNeZero := by sorry
