-- Prove2me | Theorems.hex_a0.hex_ae.Thm_GlobalTheory_SUWeakApprox_denseRange_inclR
-- name    : GlobalTheory.SUWeakApprox.denseRange_inclR
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:18:03.198129+00:00
-- url     : https://prove2.me/theorems/a0aeefc0-71f2-5603-b40f-59e68aa3622a
-- title:
--   SUWeak Approx: dense Range incl R
-- statement:
--   The SUWeak Approx construction uses the dense Range incl R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemClosureRationalPointsUnitaryGroup.lean#L151-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemClosureRationalPointsUnitaryGroup.lean#L151-L173

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Definitions.hex_9e.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLocAdele
import Definitions.hex_d6.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureDivMem
import Definitions.hex_53.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureRationalPointsUnitaryGroup
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open scoped TensorProduct
open GlobalTheory GlobalTheory.SUWeakApprox
open Matrix
open Formalism.UG hiding sigR
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem GlobalTheory.SUWeakApprox.denseRange_inclR (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
    [FiniteDimensional F E] (hd : DenseRange (algebraMap F R)) : DenseRange (inclR (F := F) (E := E) R) := by sorry
