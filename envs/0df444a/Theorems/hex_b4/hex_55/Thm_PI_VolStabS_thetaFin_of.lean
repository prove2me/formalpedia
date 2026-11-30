-- Prove2me | Theorems.hex_b4.hex_55.Thm_PI_VolStabS_thetaFin_of
-- name    : PI.VolStabS.thetaFin_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:06:08.575679+00:00
-- url     : https://prove2.me/theorems/b4558d29-c481-5286-a035-aeead076e68a
-- title:
--   Vol Stab S: theta Fin of
-- statement:
--   The Vol Stab S construction uses the theta Fin of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/NuNeFin.lean#L12-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/NuNeFin.lean#L12-L59

import Mathlib
import Definitions.hex_2b.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_NuNePos
import Definitions.hex_bd.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoMeas
import Definitions.hex_04.hex_c0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_NuNeFin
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

theorem PI.VolStabS.thetaFin_of (hLam : LamEx) (hFV : FinVolStab) (hIS : InvStab) (hAC : AdmCpt)
    (hFD : ExFDStab) (hW : Witt) (hI : InvInv) (hMO : MeasOrb) (hMG : MeasGrp) : ThetaFin := by sorry
