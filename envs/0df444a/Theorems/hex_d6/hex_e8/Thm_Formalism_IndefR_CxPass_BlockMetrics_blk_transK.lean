-- Prove2me | Theorems.hex_d6.hex_e8.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_transK
-- name    : Formalism.IndefR.CxPass.BlockMetrics.blk_transK
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:41:36.296685+00:00
-- url     : https://prove2.me/theorems/d6e875a8-7aeb-5c45-843f-d2fc13d34283
-- title:
--   Block Metrics: blk trans K
-- statement:
--   The Block Metrics construction uses the blk trans K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L440-L500
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L440-L500

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass Formalism.IndefR.CxPass.BlockMetrics
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}

theorem Formalism.IndefR.CxPass.BlockMetrics.blk_transK (B : BlockDat K G Pl0) {v0 : InfinitePlace K} (hv0 : IsConjAt v0) {s : ℕ} (h : B.Ok s)
    (X : Finset (G → K)) (hX : ∀ χ ∈ X, IsAbsIrrChar χ) (P : Subgroup G) (ψ : P →* Kˣ) (Z : Submodule K B.S.Forms)
    (hZ : ∀ g, Z ≤ Z.comap (B.r g))
    (J : Matrix (Fin (B.dZ ⟨X, ⊥, 1⟩ Z)) (Fin (B.dZ ⟨X, P, ψ⟩ Z)) K)
    (hJ : ∀ x, B.toF ⟨X, ⊥, 1⟩ Z (J *ᵥ x) = B.toF ⟨X, P, ψ⟩ Z x) :
    (B.vPr ⟨X, P, ψ⟩ * B.vE ⟨X, ⊥, 1⟩) * (B.vPr ⟨X, ⊥, 1⟩ * B.vE ⟨X, P, ψ⟩) = 1 ∧
    B.vE ⟨X, ⊥, 1⟩ * (B.vPr ⟨X, ⊥, 1⟩ * B.vE ⟨X, P, ψ⟩) = B.vE ⟨X, P, ψ⟩ ∧
    B.vE ⟨X, ⊥, 1⟩ * ((B.vPr ⟨X, ⊥, 1⟩ * B.vE ⟨X, P, ψ⟩) * (B.vPr ⟨X, P, ψ⟩ * B.vE ⟨X, ⊥, 1⟩)) =
      B.S.gaMat B.r (goodAt X P ψ) * B.vE ⟨X, ⊥, 1⟩ ∧
    (∃ NK, B.Pq ⟨X, ⊥, 1⟩ Z * ((B.vPr ⟨X, ⊥, 1⟩ * B.vE ⟨X, P, ψ⟩) * (B.vPr ⟨X, P, ψ⟩ * B.vE ⟨X, ⊥, 1⟩)) =
      NK * B.Pq ⟨X, ⊥, 1⟩ Z) ∧
    B.Pq ⟨X, ⊥, 1⟩ Z * (B.vPr ⟨X, ⊥, 1⟩ * B.vE ⟨X, P, ψ⟩) = J * B.Pq ⟨X, P, ψ⟩ Z ∧
    Function.Injective J.mulVec := by sorry
