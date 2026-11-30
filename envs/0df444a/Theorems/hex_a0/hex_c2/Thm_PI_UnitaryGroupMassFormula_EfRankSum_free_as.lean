-- Prove2me | Theorems.hex_a0.hex_c2.Thm_PI_UnitaryGroupMassFormula_EfRankSum_free_as
-- name    : PI.UnitaryGroupMassFormula.EfRankSum.free_as
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:44:12.756168+00:00
-- url     : https://prove2.me/theorems/a0c208d6-a811-4284-961b-2908bd26bd60
-- title:
--   Ef Rank Sum: free as
-- statement:
--   The Ef Rank Sum construction uses the free as property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RamificationRankSum/Lattice.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RamificationRankSum/Lattice.lean#L34-L39

import Definitions.hex_87.hex_0b.Def_Formalism_PeriodIntegrals_EfRankSum
import Definitions.hex_75.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RamificationRankSum_Lattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.EfRankSum
open Formalism.MainNotions.Gaps.EtaleWeightGaps

theorem PI.UnitaryGroupMassFormula.EfRankSum.free_as (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (K : Type) [Field K] [Algebra O K] [IsFractionRing O K]
    (A : Type) [CommRing A] [Algebra O A] [Algebra K A] [IsScalarTower O K A]
    [Module.Finite O ↥(As O A)] : Module.Free O ↥(As O A) := by sorry
