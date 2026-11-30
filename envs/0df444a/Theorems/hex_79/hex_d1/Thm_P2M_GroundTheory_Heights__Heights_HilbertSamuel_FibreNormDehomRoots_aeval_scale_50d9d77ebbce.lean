-- Prove2me | Theorems.hex_79.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomRoots_aeval_scale_50d9d77ebbce
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomRoots_aeval_scale_50d9d77ebbce
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:24:01.156274+00:00
-- url     : https://prove2.me/theorems/79d18a5e-6d22-54f6-8e18-7c117ca2ee1c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Dehom Roots aeval scale 50d9d77ebbce: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Dehom Roots aeval scale 50d9d77ebbce
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Dehom Roots aeval scale 50d9d77ebbce construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Dehom Roots aeval scale 50d9d77ebbce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PFibreNormDehomRoots.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PFibreNormDehomRoots.lean#L28-L31

import Mathlib
import Definitions.hex_95.hex_45.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormDehomRoots
import Definitions.hex_7a.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFormsGeneric
import Definitions.hex_50.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullSectionIntegral
import Definitions.hex_34.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCharpolyRootLift
import Definitions.hex_2b.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PFibreNormDehomRoots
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormDehomRoots
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomRoots_aeval_scale_50d9d77ebbce {g : MRing ι} {d : K → ℕ} (hg : IsMultiHomog g d) (y : (Σ k, ι k) → Ω) (t : K → Ω) :
    aeval (fun p => y p * t p.1) g = aeval y g * ∏ k, t k ^ d k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreNormDehomRoots».«aeval_scale» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomRoots_aeval_scale_50d9d77ebbce
