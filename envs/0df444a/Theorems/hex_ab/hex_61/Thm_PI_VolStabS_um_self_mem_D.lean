-- Prove2me | Theorems.hex_ab.hex_61.Thm_PI_VolStabS_um_self_mem_D
-- name    : PI.VolStabS.um_self_mem_D
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:06:00.990128+00:00
-- url     : https://prove2.me/theorems/ab61beb2-a677-5073-8975-c0363360d7be
-- title:
--   Vol Stab S: um self mem D
-- statement:
--   The Vol Stab S construction uses the um self mem D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/Unimod.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/Unimod.lean#L36-L37

import Mathlib
import Definitions.hex_7a.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_VolStabFromSWS
import Definitions.hex_1f.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_T2SpaceTensorProductFiniteExtension
import Definitions.hex_98.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_Unimod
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
open MeasureTheory Measure Topology Set Function
open scoped Pointwise ENNReal NNReal
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]

theorem PI.VolStabS.um_self_mem_D (Γ H : Subgroup G) (x : G) : x ∈ umD Γ H x := by sorry
