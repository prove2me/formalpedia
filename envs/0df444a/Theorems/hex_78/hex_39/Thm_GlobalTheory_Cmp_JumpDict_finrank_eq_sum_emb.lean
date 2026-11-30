-- Prove2me | Theorems.hex_78.hex_39.Thm_GlobalTheory_Cmp_JumpDict_finrank_eq_sum_emb
-- name    : GlobalTheory.Cmp.JumpDict.finrank_eq_sum_emb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:19:33.287773+00:00
-- url     : https://prove2.me/theorems/78394c6d-6754-508c-8cf8-a22593d01b46
-- title:
--   Jump Dict: finrank eq sum emb
-- statement:
--   The Jump Dict construction uses the finrank eq sum emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EventuallyClosedOfDictClosed.lean#L19-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EventuallyClosedOfDictClosed.lean#L19-L87

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_67.hex_de.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_WeightDictionaryLifting
import Definitions.hex_04.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_JumpDictionary
import Definitions.hex_ed.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SecondTwistSmallIffExactlyAtAndFinClause
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cmp GlobalTheory.Cmp.JumpDict
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.Cmp.SmallJumps
variable {Qp K LL M : Type} [Field Qp] [Field K] [Field LL] [Algebra Qp K] [Algebra Qp LL]
  [AddCommGroup M] [Module LL M] [Module Qp M] [IsScalarTower Qp LL M] [FiniteDimensional Qp K]

theorem GlobalTheory.Cmp.JumpDict.finrank_eq_sum_emb (hcard : Fintype.card (K →ₐ[Qp] LL) = finrank Qp K)
    (m : K →ₐ[Qp] Module.End LL M) (U : Submodule LL M) (hU : ∀ c, ∀ x ∈ U, m c x ∈ U)
    (E : (K →ₐ[Qp] LL) → Submodule LL M) (hE : ∀ τ x, x ∈ E τ ↔ x ∈ U ∧ ∀ c, m c x = τ c • x)
    [∀ τ, FiniteDimensional LL (E τ)] : finrank LL U = ∑ τ, finrank LL (E τ) := by sorry
