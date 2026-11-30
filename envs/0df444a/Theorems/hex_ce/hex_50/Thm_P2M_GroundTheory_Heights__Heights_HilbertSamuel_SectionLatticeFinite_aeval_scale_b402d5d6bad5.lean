-- Prove2me | Theorems.hex_ce.hex_50.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_aeval_scale_b402d5d6bad5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_aeval_scale_b402d5d6bad5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:24:39.30391+00:00
-- url     : https://prove2.me/theorems/ce50a908-e2e1-576a-aa53-9cf5f246c3fb
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite aeval scale b402d5d6bad5: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite aeval scale b402d5d6bad5
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite aeval scale b402d5d6bad5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite aeval scale b402d5d6bad5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionLatticeFinite.lean#L82-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionLatticeFinite.lean#L82-L99

import Mathlib
import Definitions.hex_fb.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionLatticeFinite
import Definitions.hex_44.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionLatticeFinite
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionLatticeFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_aeval_scale_b402d5d6bad5 {g : MRing ι} {d : K → ℕ} (hg : IsMultiHomog g d) (μ : K → Ω)
    (y : (Σ k, ι k) → Ω) :
    aeval (fun p => μ p.1 * y p) g = (∏ k, μ k ^ d k) * aeval y g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionLatticeFinite».«aeval_scale» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_aeval_scale_b402d5d6bad5
