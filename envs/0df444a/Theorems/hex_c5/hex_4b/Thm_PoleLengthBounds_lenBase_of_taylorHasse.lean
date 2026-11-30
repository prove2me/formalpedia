-- Prove2me | Theorems.hex_c5.hex_4b.Thm_PoleLengthBounds_lenBase_of_taylorHasse
-- name    : PoleLengthBounds.lenBase_of_taylorHasse
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:39:01.21251+00:00
-- url     : https://prove2.me/theorems/c54bf45f-3ff3-5e3f-9a6f-308ee46664f9
-- title:
--   Pole Length Bounds: len Base of taylor Hasse
-- statement:
--   The Pole Length Bounds construction uses the len Base of taylor Hasse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BaseLengthBound/Assembly.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BaseLengthBound/Assembly.lean#L33-L37

import Definitions.hex_f2.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_LenBaseOf
import Definitions.hex_97.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_HasseMemHK
import Definitions.hex_56.hex_b1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FiltLenF
import Definitions.hex_91.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SumAntidiagonalTuple
import Definitions.hex_8b.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorRep
import Definitions.hex_84.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_HasseSmul
import Definitions.hex_84.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_HasseVan
import Definitions.hex_ac.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_Column
import Definitions.hex_e6.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_UInjOfColumn
import Definitions.hex_24.hex_50.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_HasseOpSmul
import Definitions.hex_06.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_Assembly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PoleLengthBounds

theorem PoleLengthBounds.lenBase_of_taylorHasse (hTH : TaylorHasse) :
    ∀ {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j},
      LenBase (X := X) (ka := ka) (wL := wL) (wF := wF) := by sorry
