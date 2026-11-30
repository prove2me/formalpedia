-- Prove2me | Theorems.hex_d1.hex_35.Thm_MassDataMassesW_SplitW_prodFirstProjection_smul
-- name    : MassDataMassesW.SplitW.prodFirstProjection_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:17:47.886693+00:00
-- url     : https://prove2.me/theorems/d135c5d3-6d55-5b70-95f9-1eead23ed8cb
-- title:
--   Split W: prod First Projection smul
-- statement:
--   The Split W construction uses the prod First Projection smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/ProdFirstProjectionSmul.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/ProdFirstProjectionSmul.lean#L22-L26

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

theorem MassDataMassesW.SplitW.prodFirstProjection_smul (c : R1 × R2) (z : (R1 × R2) ⊗[F] E) : q1 R1 R2 (c • z) = c.1 • q1 R1 R2 z := by sorry
