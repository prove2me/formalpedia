-- Prove2me | Theorems.hex_c7.hex_38.Thm_MassDataMassesW_SplitW_continuous_second_factor_incl
-- name    : MassDataMassesW.SplitW.continuous_second_factor_incl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:54:21.582252+00:00
-- url     : https://prove2.me/theorems/c7386b45-f562-52a5-b75c-556f4fbeab4d
-- title:
--   Split W: continuous second factor incl
-- statement:
--   The Split W construction uses the continuous second factor incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/ProdFirstProjectionSmul.lean#L130-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/ProdFirstProjectionSmul.lean#L130-L134

import Mathlib
import Definitions.hex_8b.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_StrongApproxN
import Definitions.hex_dc.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ProdFirstProjectionSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataMassesW MassDataMassesW.SplitW
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable (R1 R2 : Type) [CommRing R1] [Algebra F R1] [CommRing R2] [Algebra F R2]
variable [TopologicalSpace R1] [TopologicalSpace R2]

theorem MassDataMassesW.SplitW.continuous_second_factor_incl : Continuous (j2 (F := F) (E := E) R1 R2) := by sorry
