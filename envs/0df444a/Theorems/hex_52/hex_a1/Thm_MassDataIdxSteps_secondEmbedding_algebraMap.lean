-- Prove2me | Theorems.hex_52.hex_a1.Thm_MassDataIdxSteps_secondEmbedding_algebraMap
-- name    : MassDataIdxSteps.secondEmbedding_algebraMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:46:23.447714+00:00
-- url     : https://prove2.me/theorems/52a16a30-bebd-5984-b1c1-302d8d1c131a
-- title:
--   Mass Data Idx Steps: second Embedding algebra Map
-- statement:
--   The Mass Data Idx Steps construction uses the second Embedding algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondEmbeddingAlgebraMap.lean#L37-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondEmbeddingAlgebraMap.lean#L37-L45

import Mathlib
import Definitions.hex_87.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatBasisAllOfBack
import Definitions.hex_27.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondEmbeddingAlgebraMap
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
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets NumberField IsDedekindDomain Formalism.BasicNotions
  Formalism.L2.SG.HidaSetting
open scoped TensorProduct Matrix
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)

theorem MassDataIdxSteps.secondEmbedding_algebraMap (f : X.B.I.F) : iota2 X p θ (algebraMap X.B.I.F X.B.I.E f) = algebraMap X.B.I.F (FpX X p) f := by sorry
