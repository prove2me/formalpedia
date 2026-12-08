-- Prove2me | Theorems.hex_62.hex_a4.Thm_GlobalTheory_CompanionTheory_SuppFinTw_exists_cover
-- name    : GlobalTheory.CompanionTheory.SuppFinTw.exists_cover
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:40:43.24548+00:00
-- url     : https://prove2.me/theorems/62a45379-6683-5854-b487-d855afb38872
-- title:
--   Supp Fin Tw: exists cover
-- statement:
--   The Supp Fin Tw construction uses the exists cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteSupportOfTwist.lean#L197-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteSupportOfTwist.lean#L197-L339

import Mathlib
import Definitions.hex_ed.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfTwistConjugatePlace
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_bf.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSupportOfTwist
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SuppFinTw
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
open scoped Pointwise

theorem GlobalTheory.CompanionTheory.SuppFinTw.exists_cover (hU : GlobalTheory.BCT.Unr E) (LS : LocSupp) (UA : UnitAE) {S : Set (Pl E)} (hS : IsSection S)
    {φ₁ φ₂ : ∀ w : Pl E, GLw a w × GLw b w → ℂ} (h₁ : IsTestP φ₁) (h₂ : IsTestP φ₂)
    (δ₁ : GL (Fin a) E) (δ₂ : GL (Fin b) E) (e₁ : polE δ₁ ∈ Ell E a) (e₂ : polE δ₂ ∈ Ell E b) :
    ∃ F : Set (Gf E a b), F.Finite ∧ ∀ x, orbFn S φ₁ φ₂ δ₁ δ₂ x ≠ 0 →
      ∃ t ∈ twCent (thP E a b) (dG δ₁ δ₂), ∃ f ∈ F, ∃ k ∈ KK E a b, x = t * f * k := by sorry
