-- Prove2me | Theorems.hex_ac.hex_d6.Thm_PI_LocMassTypW_kUnip1_of
-- name    : PI.LocMassTypW.kUnip1_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:56:39.399569+00:00
-- url     : https://prove2.me/theorems/acd6a6f8-d9ce-5219-8bae-5df300866882
-- title:
--   Loc Mass Typ W: k Unip1 of
-- statement:
--   The Loc Mass Typ W construction uses the k Unip1 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/KUnip1Of.lean#L75-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/KUnip1Of.lean#L75-L243

import Definitions.hex_21.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WittGen
import Definitions.hex_a1.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_HermitianFormStandardFrameVanishes
import Definitions.hex_e9.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_MemSecondProjectionIff
import Definitions.hex_61.hex_1e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_KUnip1Of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
open scoped TensorProduct

theorem PI.LocMassTypW.kUnip1_of (hS : SplitR) : KUnip1 := by sorry
