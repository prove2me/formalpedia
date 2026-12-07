-- Prove2me | Theorems.hex_66.hex_39.Thm_GlobalTheory_CompanionTheory_SuppFinTw_finite_cover
-- name    : GlobalTheory.CompanionTheory.SuppFinTw.finite_cover
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:38:33.080826+00:00
-- url     : https://prove2.me/theorems/66393d9d-5508-5571-a23c-c00a8067228e
-- title:
--   Supp Fin Tw: finite cover
-- statement:
--   The Supp Fin Tw construction uses the finite cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteSupportOfTwist.lean#L128-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteSupportOfTwist.lean#L128-L166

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

theorem GlobalTheory.CompanionTheory.SuppFinTw.finite_cover {S : Set (Pl E)} (hS : IsSection S) (R : Finset (Pl E)) (hR : ∀ w ∈ R, w ∈ S)
    (B B' : ∀ w : Pl E, Set (GLw a w × GLw b w)) (hB : ∀ w ∈ S, IsCompact (B w)) (hB' : ∀ w ∈ S, IsCompact (B' w))
    (hK : ∀ w ∈ S, w ∉ R → B w ⊆ K2 a b w) (hK' : ∀ w ∈ S, w ∉ R → B' w ⊆ K2 a b w) :
    ∃ F : Set (Gf E a b), F.Finite ∧ ∀ x, (∀ w ∈ S, atH a b w x ∈ B w ∧ atH a b w (thP E a b x) ∈ B' w) →
      ∃ f ∈ F, ∃ k ∈ KK E a b, x = f * k := by sorry
