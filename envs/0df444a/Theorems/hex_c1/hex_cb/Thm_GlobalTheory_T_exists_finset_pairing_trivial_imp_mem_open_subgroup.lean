-- Prove2me | Theorems.hex_c1.hex_cb.Thm_GlobalTheory_T_exists_finset_pairing_trivial_imp_mem_open_subgroup
-- name    : GlobalTheory.T.exists_finset_pairing_trivial_imp_mem_open_subgroup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:20:25.036369+00:00
-- url     : https://prove2.me/theorems/c1cb86fd-b138-58fa-b695-c5ece4f635c5
-- title:
--   T: exists finset pairing trivial imp mem open subgroup
-- statement:
--   The T construction uses the exists finset pairing trivial imp mem open subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilOrthogonalFiniteCoverStatement.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilOrthogonalFiniteCoverStatement.lean#L11-L18

import Mathlib
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOrthogonalFiniteCover
import Mathlib
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulFix
import Definitions.hex_5a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOrthogonalFiniteCoverStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
open MeasureTheory

theorem GlobalTheory.T.exists_finset_pairing_trivial_imp_mem_open_subgroup : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E),
    B.IsGood σ → ∀ (nS nT : ℕ) (JS : Matrix (Fin nS) (Fin nS) E) (JT : Matrix (Fin nT) (Fin nT) E),
      IsHermND σ JS → IsHermND σ JT → ∀ ξ₀ : E, ξ₀ ≠ 0 → σ ξ₀ = -ξ₀ →
      ∀ e, IsSplitIdemF σ e → ∀ U : AddSubgroup (WOF F E nS nT), IsOpen (U : Set (WOF F E nS nT)) →
        ∃ G : Finset (WOF F E nS nT), (∀ g ∈ G, ∀ i j, e * g i j = g i j) ∧
          ∀ y : WOF F E nS nT, (∀ i j, cAF σ e * y i j = y i j) →
            (∀ g ∈ G, B.ψ (symplOHF σ JS JT ξ₀ g y - symplOHF σ JS JT ξ₀ y g) = 1) → y ∈ U := by sorry
