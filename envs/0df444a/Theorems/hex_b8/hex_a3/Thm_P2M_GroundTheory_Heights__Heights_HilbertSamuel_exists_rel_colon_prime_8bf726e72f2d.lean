-- Prove2me | Theorems.hex_b8.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_rel_colon_prime_8bf726e72f2d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_rel_colon_prime_8bf726e72f2d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:27:55.03981+00:00
-- url     : https://prove2.me/theorems/b8a382ac-e631-50e9-a54b-07b8332ce29a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel exists rel colon prime 8bf726e72f2d: P2 M Ground Theory Heights  Heights Hilbert Samuel exists rel colon prime 8bf726e72f2d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel exists rel colon prime 8bf726e72f2d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel exists rel colon prime 8bf726e72f2d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PModulePieceHilbertChain.lean#L19-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PModulePieceHilbertChain.lean#L19-L76

import Mathlib
import Definitions.hex_08.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_TwoBlockModule
import Definitions.hex_fd.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ExistsMPrimeFiltration
import Definitions.hex_0b.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PModulePieceHilbertChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
attribute [local instance 2000] lexDecEq
attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_rel_colon_prime_8bf726e72f2d (J₁ J : Ideal (MRing ι)) (hJ₁ : IsMultiHomogIdeal J₁)
    (hJ : IsMultiHomogIdeal J) (hle : J ≤ J₁) (hne : J ≠ J₁) :
    ∃ (f : MRing ι) (c : K → ℕ), IsMultiHomog f c ∧ f ∈ J₁ ∧ f ∉ J ∧
      (J.colon {f}).IsPrime ∧ IsMultiHomogIdeal (J.colon {f}) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«exists_rel_colon_prime» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_rel_colon_prime_8bf726e72f2d
