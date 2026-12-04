-- Prove2me | Theorems.hex_5c.hex_cb.Thm_GlobalTheory_Pst_LetterDim_sum_finrank_eigen
-- name    : GlobalTheory.Pst.LetterDim.sum_finrank_eigen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:33:46.909663+00:00
-- url     : https://prove2.me/theorems/5ccb9d89-593f-5c4d-ac88-0a5213f1f650
-- title:
--   Letter Dim: sum finrank eigen
-- statement:
--   The Letter Dim construction uses the sum finrank eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankLetterHomComp.lean#L87-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankLetterHomComp.lean#L87-L133

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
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
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module GlobalTheory.Pst
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.LetterDim
variable {L U D : Type} [Field L] [Field U] [AddCommGroup D] [Module L D] (m : U →+* End L D)
  {F : Type} [Field F]

theorem GlobalTheory.Pst.LetterDim.sum_finrank_eigen {k : Type} [Field k] [Algebra k L] [Algebra k F] [IsAlgClosed F]
    [FiniteDimensional k L] [Algebra.IsSeparable k L] {W : Type} [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (r : L →+* End F W)
    (hr : ∀ c : k, r (algebraMap k L c) = algebraMap F (End F W) (algebraMap k F c)) :
    ∑ s : L →ₐ[k] F, finrank F ↥(⨅ a, (r a).eigenspace (s a)) = finrank F W := by sorry
