-- Prove2me | Theorems.hex_c8.hex_79.Thm_MassDataIdxSteps_secondEmbedding_eq_star
-- name    : MassDataIdxSteps.secondEmbedding_eq_star
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:23:37.947559+00:00
-- url     : https://prove2.me/theorems/c87958d8-c015-52f2-b394-89b6e9cfadc8
-- title:
--   Mass Data Idx Steps: second Embedding eq star
-- statement:
--   The Mass Data Idx Steps construction uses the second Embedding eq star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondEmbeddingEqStar.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondEmbeddingEqStar.lean#L21-L26

import Mathlib
import Definitions.hex_65.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FirstRaisingMemEquivariant
import Definitions.hex_a0.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondEmbeddingEqStar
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
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)

theorem MassDataIdxSteps.secondEmbedding_eq_star (hθ : IsSplitEquiv X p θ) (e : X.B.I.E) : iota2 X p θ e = iota1 X p θ (star e) := by sorry
