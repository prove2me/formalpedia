-- Prove2me | Theorems.hex_c2.hex_58.Thm_PositivityTheory_HtPt_Famproj_factor_of_frame
-- name    : PositivityTheory.HtPt.Famproj.factor_of_frame
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:44:22.483337+00:00
-- url     : https://prove2.me/theorems/c25880dc-5604-53ab-abc4-497734f27cf9
-- title:
--   Famproj: factor of frame
-- statement:
--   The Famproj construction uses the factor of frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FamprojAlg.lean#L92-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FamprojAlg.lean#L92-L137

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
variable {A Ω V : Type} [CommRing A] [Field Ω] [Algebra A Ω] [AddCommGroup V] [Module Ω V] [Module A V]
  [IsScalarTower A Ω V]

theorem PositivityTheory.HtPt.Famproj.factor_of_frame (hA : Function.Injective (algebraMap A Ω)) (m : Ideal A) [hm : m.IsPrime] (R : Subring Ω)
    (hR : ∀ r ∈ R, ∃ t ∉ m, ∃ a : A, algebraMap A Ω t * r = algebraMap A Ω a) (M : Submodule A V) (hM : M.FG)
    {r : ℕ} (b : Fin r → V) (hb : LinearIndependent Ω b)
    (he : Submodule.span R (M : Set V) = Submodule.span R (Set.range b)) :
    ∃ (N : Type) (_ : AddCommGroup N) (_ : Module A N) (_ : Module.Projective A N)
      (f : M →ₗ[A] N) (g : N →ₗ[A] M) (t : A), t ∉ m ∧ ∀ x, g (f x) = t • x := by sorry
