-- Prove2me | Theorems.hex_c6.hex_98.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialShift_norm_prod_le_b9b7b19e7f3c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialShift_norm_prod_le_b9b7b19e7f3c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:49:55.445131+00:00
-- url     : https://prove2.me/theorems/c698fd15-3d9d-518f-aa8f-08ac4ad8061f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Shift norm prod le b9b7b19e7f3c: P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Shift norm prod le b9b7b19e7f3c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Shift norm prod le b9b7b19e7f3c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Shift norm prod le b9b7b19e7f3c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMonomialShift.lean#L25-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMonomialShift.lean#L25-L57

import Mathlib
import Definitions.hex_d7.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMonomialShift
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_91.hex_b8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogXpow
import Definitions.hex_ad.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMonomialShift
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialShift
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialShift_norm_prod_le_b9b7b19e7f3c {P : Ideal (MRing ι)} {A : HermLine ι} {a : K → ℕ} (hM : MonomialsBounded P A a)
    (c : ∀ k, ι k) (j n : ℕ) {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts P) :
    ‖∏ k, z ⟨k, c k⟩ ^ (j * a k + n)‖ ≤ A.h z ^ j * (fsH ι).h z ^ n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«MonomialShift».«norm_prod_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialShift_norm_prod_le_b9b7b19e7f3c
