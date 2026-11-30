-- Prove2me | Theorems.hex_58.hex_19.Thm_PositivityTheory_HtPt_Famproj_factor_omHT
-- name    : PositivityTheory.HtPt.Famproj.factor_omHT
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:43:56.987883+00:00
-- url     : https://prove2.me/theorems/5819b957-91cd-5946-a8c7-83c423147480
-- title:
--   Famproj: factor om HT
-- statement:
--   The Famproj construction uses the factor om HT property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FamprojAlg.lean#L352-L422
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FamprojAlg.lean#L352-L422

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_ba.hex_e4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FamprojAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Famproj
open NumberField GlobalTheory.CompanionTheory.Ar.HT
variable {A Ω : Type} [CommRing A] [Field Ω] [Algebra A Ω] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {p R N : ℕ} {V : Type} [AddCommGroup V] [Module Ω V] [Module A V] [IsScalarTower A Ω V]
  (D : HTChart A Ω c p R N V)

theorem PositivityTheory.HtPt.Famproj.factor_omHT (m : Ideal A) [hm : m.IsPrime] (hp : (p : A) ∉ m) (σ : E →+* Ω) (t : A) (ht : t ∉ m)
    (hσ : ∀ k, algebraMap A Ω t * σ (dualInt E k) ∈ (algebraMap A Ω).range) :
    ∃ (N : Type) (_ : AddCommGroup N) (_ : Module A N) (_ : Module.Projective A N)
      (f : D.omHT σ →ₗ[A] N) (g : N →ₗ[A] D.omHT σ) (t : A), t ∉ m ∧ ∀ x, g (f x) = t • x := by sorry
