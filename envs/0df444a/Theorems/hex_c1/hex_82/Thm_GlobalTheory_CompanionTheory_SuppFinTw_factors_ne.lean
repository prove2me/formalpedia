-- Prove2me | Theorems.hex_c1.hex_82.Thm_GlobalTheory_CompanionTheory_SuppFinTw_factors_ne
-- name    : GlobalTheory.CompanionTheory.SuppFinTw.factors_ne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:42:00.870023+00:00
-- url     : https://prove2.me/theorems/c1822ae5-3dc8-5ac4-8689-840dcf3bcae0
-- title:
--   Supp Fin Tw: factors ne
-- statement:
--   The Supp Fin Tw construction uses the factors ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteSupportOfTwist.lean#L173-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteSupportOfTwist.lean#L173-L195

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

theorem GlobalTheory.CompanionTheory.SuppFinTw.factors_ne {S : Set (Pl E)} {φ₁ φ₂ : ∀ w : Pl E, GLw a w × GLw b w → ℂ} (h₁ : IsTestP φ₁) (h₂ : IsTestP φ₂)
    (y : Gf E a b) (h : finFn S φ₁ φ₂ y ≠ 0) (w : Pl E) (hw : w ∈ S) :
    φ₁ w (atH a b w y) ≠ 0 ∧ (IsSplitAt w → φ₂ w (atH a b w (thP E a b y)) ≠ 0) := by sorry
