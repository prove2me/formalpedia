-- Prove2me | Theorems.hex_5d.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockBirationalHilbert_aeval_monomial_int_3c3c301736a3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockBirationalHilbert_aeval_monomial_int_3c3c301736a3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:16:40.4986+00:00
-- url     : https://prove2.me/theorems/5d6f45cb-553b-52d3-8b4c-21cf6b434637
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Birational Hilbert aeval monomial int 3c3c301736a3: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Birational Hilbert aeval monomial
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Birational Hilbert aeval monomial int 3c3c301736a3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Birational Hilbert aeval monomial int 3c3c301736a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHeightsirationalHilb.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHeightsirationalHilb.lean#L60-L62

import Mathlib
import Definitions.hex_2e.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHeightsirationalHilb
import Definitions.hex_90.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbFnValueSpan
import Definitions.hex_a9.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHeightsirationalHilb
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockBirationalHilbert
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
omit [Fintype K] [∀ k, Fintype (ι k)] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockBirationalHilbert_aeval_monomial_int_3c3c301736a3 (y : (Σ k, ι k) → Ω) (γ : (Σ k, ι k) →₀ ℕ) (r : ℤ) :
    aeval y (monomial γ r : MRing ι) = ((r : ℚ) : Ω) * aeval y (monomial γ (1 : ℤ) : MRing ι) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockBirationalHilbert».«aeval_monomial_int» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockBirationalHilbert_aeval_monomial_int_3c3c301736a3
