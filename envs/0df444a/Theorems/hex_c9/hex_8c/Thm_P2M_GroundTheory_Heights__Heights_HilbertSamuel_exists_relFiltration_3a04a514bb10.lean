-- Prove2me | Theorems.hex_c9.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_relFiltration_3a04a514bb10
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_relFiltration_3a04a514bb10
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:26:40.375764+00:00
-- url     : https://prove2.me/theorems/c98cfc9d-03a8-54b9-bd50-dda3295760e7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel exists rel Filtration 3a04a514bb10: P2 M Ground Theory Heights  Heights Hilbert Samuel exists rel Filtration 3a04a514bb10
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel exists rel Filtration 3a04a514bb10 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel exists rel Filtration 3a04a514bb10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PModulePieceHilbertChain.lean#L78-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PModulePieceHilbertChain.lean#L78-L106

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_relFiltration_3a04a514bb10 (J₁ : Ideal (MRing ι)) (hJ₁ : IsMultiHomogIdeal J₁) (J : Ideal (MRing ι))
    (hJ : IsMultiHomogIdeal J) (hle : J ≤ J₁) :
    ∃ (N : ℕ) (F : Fin (N + 1) → Ideal (MRing ι)) (f : Fin N → MRing ι) (c : Fin N → K → ℕ)
      (q : Fin N → Ideal (MRing ι)),
      F 0 = J ∧ F (Fin.last N) = J₁ ∧ ∀ j : Fin N,
        IsMultiHomog (f j) (c j) ∧ f j ∈ J₁ ∧ F j.succ = F j.castSucc ⊔ Ideal.span {f j} ∧
        (q j).IsPrime ∧ IsMultiHomogIdeal (q j) ∧
        ∀ g, g ∈ q j ↔ g * f j ∈ F j.castSucc := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«exists_relFiltration» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_relFiltration_3a04a514bb10
