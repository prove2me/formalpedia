-- Prove2me | Theorems.hex_d2.hex_fc.Thm_GlobalTheory_SepReal_exp_embL
-- name    : GlobalTheory.SepReal.exp_embL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:50:41.975855+00:00
-- url     : https://prove2.me/theorems/d2fc9cec-7568-51a8-a41c-57c456b6ab86
-- title:
--   Sep Real: exp emb L
-- statement:
--   The Sep Real construction uses the exp emb L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryStabiliserEmbeddingNormLaws.lean#L257-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryStabiliserEmbeddingNormLaws.lean#L257-L270

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_99.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryStabiliserEmbeddingNormLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SepReal
variable {n : ℕ}
variable (e : Option (Fin n) ≃ Fin (n + 1))
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem GlobalTheory.SepReal.exp_embL (X : Mat n) : NormedSpace.exp (embL e X) = embH e (NormedSpace.exp X) := by sorry
