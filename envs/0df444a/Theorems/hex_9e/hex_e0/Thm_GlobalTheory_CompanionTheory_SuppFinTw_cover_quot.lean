-- Prove2me | Theorems.hex_9e.hex_e0.Thm_GlobalTheory_CompanionTheory_SuppFinTw_cover_quot
-- name    : GlobalTheory.CompanionTheory.SuppFinTw.cover_quot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:40:49.658631+00:00
-- url     : https://prove2.me/theorems/9ee02aee-3368-5eb7-a17c-be10a9d5b63f
-- title:
--   Supp Fin Tw: cover quot
-- statement:
--   The Supp Fin Tw construction uses the cover quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteSupportOfTwist.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteSupportOfTwist.lean#L22-L31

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

theorem GlobalTheory.CompanionTheory.SuppFinTw.cover_quot {G : Type} [Group G] (H K : Subgroup G) (A F : Set G) (hF : F.Finite)
    (hA : ∀ x ∈ A, ∃ h ∈ H, ∃ f ∈ F, ∃ k ∈ K, x = h * f * k) :
    {q : DoubleCoset.Quotient (H : Set G) (K : Set G) | ∃ k ∈ K, Quotient.out q * k ∈ A}.Finite := by sorry
