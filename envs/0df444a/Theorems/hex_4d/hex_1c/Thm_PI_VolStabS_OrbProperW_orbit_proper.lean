-- Prove2me | Theorems.hex_4d.hex_1c.Thm_PI_VolStabS_OrbProperW_orbit_proper
-- name    : PI.VolStabS.OrbProperW.orbit_proper
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:59:27.739664+00:00
-- url     : https://prove2.me/theorems/4d1cec3c-4fd4-5b58-83a3-76742f64e7d7
-- title:
--   Orb Proper W: orbit proper
-- statement:
--   The Orb Proper W construction uses the orbit proper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/OrbProper.lean#L34-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/OrbProper.lean#L34-L75

import Mathlib
import Definitions.hex_3f.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_NuNeLam
import Definitions.hex_e4.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_OrbTupFin
import Definitions.hex_c8.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoGram
import Definitions.hex_ff.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TensTop
import Definitions.hex_98.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_Unimod
import Definitions.hex_10.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensPos
import Definitions.hex_17.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_OrbProper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS PI.VolStabS.OrbProperW
open PI.VolStabS Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory
  PI.VolFromSW Set Topology
open scoped TensorProduct Pointwise
variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SigmaCompactSpace G]
  [MulAction G X] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [ContinuousSMul G X]

theorem PI.VolStabS.OrbProperW.orbit_proper (x0 : X) (hcl : IsClosed (MulAction.orbit G x0)) (K : Set X)
    (hK : IsCompact K) :
    IsCompact ((fun q : G ⧸ MulAction.stabilizer G x0 => q.out • x0) ⁻¹' K) := by sorry
