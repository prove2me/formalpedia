-- Prove2me | Theorems.hex_b3.hex_23.Thm_P2M_Formalism_IndefR_CxPass_BlockMetrics_quot_transfer__ccf423cc79fc
-- name    : P2M_Formalism_IndefR_CxPass_BlockMetrics_quot_transfer__ccf423cc79fc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:41:26.775083+00:00
-- url     : https://prove2.me/theorems/b323257a-7721-55e9-bf09-03b79450128d
-- title:
--   P2 M Formalism Indef R Cx Pass Block Metrics quot transfer  ccf423cc79fc: P2 M Formalism Indef R Cx Pass Block Metrics quot transfer  ccf423cc79fc
-- statement:
--   The P2 M Formalism Indef R Cx Pass Block Metrics quot transfer  ccf423cc79fc construction uses the P2 M Formalism Indef R Cx Pass Block Metrics quot transfer  ccf423cc79fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L677-L684
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L677-L684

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

theorem P2M_Formalism_IndefR_CxPass_BlockMetrics_quot_transfer__ccf423cc79fc (B : BlockDat K G Pl0) {v0 : InfinitePlace K} (hv0 : IsConjAt v0) {s : ℕ} (h : B.Ok s)
    (X : Finset (G → K)) (hX : ∀ χ ∈ X, IsAbsIrrChar χ) (P : Subgroup G) (ψ : P →* Kˣ) (Z : Submodule K B.S.Forms)
    (hZ : ∀ g, Z ≤ Z.comap (B.r g))
    (J : Matrix (Fin (B.dZ ⟨X, ⊥, 1⟩ Z)) (Fin (B.dZ ⟨X, P, ψ⟩ Z)) K)
    (hJ : ∀ x, B.toF ⟨X, ⊥, 1⟩ Z (J *ᵥ x) = B.toF ⟨X, P, ψ⟩ Z x) (v : InfinitePlace K) (x y : Fin (B.dZ ⟨X, P, ψ⟩ Z) → K) :
    Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) (B.XQ ⟨X, P, ψ⟩ Z) v x y =
      (((Nat.card P : ℝ)⁻¹ : ℝ) : ℂ) * Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) (B.XQ ⟨X, ⊥, 1⟩ Z) v (J *ᵥ x) (J *ᵥ y) := by sorry

alias «Formalism».«IndefR».«CxPass».«BlockMetrics».«quot_transfer'» := P2M_Formalism_IndefR_CxPass_BlockMetrics_quot_transfer__ccf423cc79fc
