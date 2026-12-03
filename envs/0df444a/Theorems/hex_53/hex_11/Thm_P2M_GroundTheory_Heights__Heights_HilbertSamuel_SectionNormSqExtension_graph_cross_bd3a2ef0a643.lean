-- Prove2me | Theorems.hex_53.hex_11.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_graph_cross_bd3a2ef0a643
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_graph_cross_bd3a2ef0a643
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T01:42:29.148737+00:00
-- url     : https://prove2.me/theorems/53111393-0fcf-5546-a291-e45f1f239b34
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension graph cross bd3a2ef0a643: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension graph cross bd3a2ef0
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension graph cross bd3a2ef0a643 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension graph cross bd3a2ef0a643 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionNormSqExtension.lean#L182-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionNormSqExtension.lean#L182-L211

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
import Definitions.hex_27.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_Pointwise
import Definitions.hex_fc.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionNormSqExtension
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
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {N : ℕ}
variable {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} {A : HermLine ι} {m : ℕ} {v : Fin N → Ω}
  {d e : (∀ k, ι k) → K → ℕ} {G : (∀ k, ι k) → Fin N → MRing ι} {F : Finset (MRing ι × (K → ℕ))}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_graph_cross_bd3a2ef0a643 (hGy : ∀ c j, aeval y (G c j) = v j * aeval y (chartMon c (d c)))
    (hG : ∀ c j, IsMultiHomog (G c j) (e c)) (c₀ : ∀ k, ι k)
    {z w : (Σ k, addIdx ι N k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal (addBlock y v)))
    (hw : IsConeTangent (Int.castRingHom ℂ) (mCoordIdeal (addBlock y v)) z w) (j j' : Fin N) :
    z ⟨none, j⟩ * ev (G c₀ j') (basePart₂ z) = z ⟨none, j'⟩ * ev (G c₀ j) (basePart₂ z) ∧
      w ⟨none, j⟩ * ev (G c₀ j') (basePart₂ z) + z ⟨none, j⟩ * fderiv ℂ (ev (G c₀ j')) (basePart₂ z) (basePart₂ w) =
        w ⟨none, j'⟩ * ev (G c₀ j) (basePart₂ z) + z ⟨none, j'⟩ * fderiv ℂ (ev (G c₀ j)) (basePart₂ z) (basePart₂ w) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«graph_cross» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_graph_cross_bd3a2ef0a643
