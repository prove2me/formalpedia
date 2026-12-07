-- Prove2me | Theorems.hex_d3.hex_51.Thm_GlobalTheory_CompanionTheory_LeibTrivBlock_nonempty_actFst_equiv_prod2
-- name    : GlobalTheory.CompanionTheory.LeibTrivBlock.nonempty_actFst_equiv_prod2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:47.81538+00:00
-- url     : https://prove2.me/theorems/d3518b78-3e13-5f67-af2a-97e21f0dee2f
-- title:
--   Leib Triv Block: nonempty act Fst equiv prod2
-- statement:
--   The Leib Triv Block construction uses the nonempty act Fst equiv prod2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RestrictionProductRankZeroRight.lean#L139-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RestrictionProductRankZeroRight.lean#L139-L147

import Mathlib
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiProductSingleFactorEquiv
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
import Definitions.hex_cc.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionProductRankZeroRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibTrivBlock
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.LeibTrivBlock.nonempty_actFst_equiv_prod2 {i : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π₁ : Representation ℂ (GL (Fin (i + 1)) k) V) (π₂ : Representation ℂ (GL (Fin 0) k) W)
    (h₁ : IsSmooth π₁) (h₂ : IsSmooth π₂) :
    Nonempty ((show Representation ℂ (GL (Fin (i + 1 + 0)) k) (V ⊗[ℂ] W) from actFst π₁ π₂).Equiv
      (prod2 (rfl : (i + 1) + 0 = (i + 1) + 0) π₁ π₂)) := by sorry
