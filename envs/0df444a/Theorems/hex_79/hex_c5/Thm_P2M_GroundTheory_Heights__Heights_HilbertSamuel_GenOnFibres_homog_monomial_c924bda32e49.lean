-- Prove2me | Theorems.hex_79.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_monomial_c924bda32e49
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_monomial_c924bda32e49
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:06:30.443811+00:00
-- url     : https://prove2.me/theorems/79c5a107-9612-5b96-8e1d-022904dc4aae
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres homog monomial c924bda32e49: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres homog monomial c924bda32e49
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres homog monomial c924bda32e49 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres homog monomial c924bda32e49 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L22-L26

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {R : Type} [CommRing R]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_monomial_c924bda32e49 (m : (Σ k, ι k) →₀ ℕ) (r : R) (a : K → ℕ) (h : ∀ k, ∑ i, m ⟨k, i⟩ = a k) :
    IsMultiHomog (monomial m r : MRingOver R ι) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenOnFibres».«homog_monomial» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_monomial_c924bda32e49
