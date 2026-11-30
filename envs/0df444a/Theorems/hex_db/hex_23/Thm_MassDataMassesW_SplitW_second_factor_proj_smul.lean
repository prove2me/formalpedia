-- Prove2me | Theorems.hex_db.hex_23.Thm_MassDataMassesW_SplitW_second_factor_proj_smul
-- name    : MassDataMassesW.SplitW.second_factor_proj_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:17:51.203985+00:00
-- url     : https://prove2.me/theorems/db23602e-10d8-5b9b-a0a8-a49eda1979f1
-- title:
--   Split W: second factor proj smul
-- statement:
--   The Split W construction uses the second factor proj smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/ProdFirstProjectionSmul.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/ProdFirstProjectionSmul.lean#L28-L32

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

theorem MassDataMassesW.SplitW.second_factor_proj_smul (c : R1 × R2) (z : (R1 × R2) ⊗[F] E) : q2 R1 R2 (c • z) = c.2 • q2 R1 R2 z := by sorry
