-- Prove2me | Theorems.hex_a9.hex_98.Thm_PI_SRW_mem_orth_iff
-- name    : PI.SRW.mem_orth_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:03:21.785495+00:00
-- url     : https://prove2.me/theorems/a998ccd5-1ebc-5446-b67e-3ec7fc0dccb3
-- title:
--   SRW: mem orth iff
-- statement:
--   The SRW construction uses the mem orth iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SesquilinearRowSplitting/FrameReduction.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SesquilinearRowSplitting/FrameReduction.lean#L41-L43

import Mathlib
import Definitions.hex_e0.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStepOf
import Definitions.hex_57.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_RetractionReduction
import Definitions.hex_1f.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_SesquilinearRepresentation
import Definitions.hex_5c.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_DualFamilyExists
import Definitions.hex_46.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_FrameReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.SRW

theorem PI.SRW.mem_orth_iff {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
    {U : Submodule E S.V} {v : S.V} : v ∈ orth S U ↔ ∀ x ∈ U, S.hT x v = 0 := by sorry
