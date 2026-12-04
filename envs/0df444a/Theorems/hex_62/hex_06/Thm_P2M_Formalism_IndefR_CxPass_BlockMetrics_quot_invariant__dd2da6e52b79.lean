-- Prove2me | Theorems.hex_62.hex_06.Thm_P2M_Formalism_IndefR_CxPass_BlockMetrics_quot_invariant__dd2da6e52b79
-- name    : P2M_Formalism_IndefR_CxPass_BlockMetrics_quot_invariant__dd2da6e52b79
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:40:57.820018+00:00
-- url     : https://prove2.me/theorems/6206505b-0957-5d92-9389-aa1583e7201b
-- title:
--   P2 M Formalism Indef R Cx Pass Block Metrics quot invariant  dd2da6e52b79: P2 M Formalism Indef R Cx Pass Block Metrics quot invariant  dd2da6e52b79
-- statement:
--   The P2 M Formalism Indef R Cx Pass Block Metrics quot invariant  dd2da6e52b79 construction uses the P2 M Formalism Indef R Cx Pass Block Metrics quot invariant  dd2da6e52b79 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L686-L691
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L686-L691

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

theorem P2M_Formalism_IndefR_CxPass_BlockMetrics_quot_invariant__dd2da6e52b79 (B : BlockDat K G Pl0) {v0 : InfinitePlace K} (hv0 : IsConjAt v0) {s : ℕ} (h : B.Ok s)
    (X : Finset (G → K)) (hX : ∀ χ ∈ X, IsAbsIrrChar χ) (Z : Submodule K B.S.Forms) (hZ : ∀ g, Z ≤ Z.comap (B.r g)) (g : G)
    (ρ : Matrix (Fin (B.dZ ⟨X, ⊥, 1⟩ Z)) (Fin (B.dZ ⟨X, ⊥, 1⟩ Z)) K)
    (hρ : ∀ x, B.toF ⟨X, ⊥, 1⟩ Z (ρ *ᵥ x) = B.r g (B.toF ⟨X, ⊥, 1⟩ Z x)) (v : InfinitePlace K) (x y : Fin (B.dZ ⟨X, ⊥, 1⟩ Z) → K) :
    Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) (B.XQ ⟨X, ⊥, 1⟩ Z) v (ρ *ᵥ x) (ρ *ᵥ y) = Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) (B.XQ ⟨X, ⊥, 1⟩ Z) v x y := by sorry

alias «Formalism».«IndefR».«CxPass».«BlockMetrics».«quot_invariant'» := P2M_Formalism_IndefR_CxPass_BlockMetrics_quot_invariant__dd2da6e52b79
