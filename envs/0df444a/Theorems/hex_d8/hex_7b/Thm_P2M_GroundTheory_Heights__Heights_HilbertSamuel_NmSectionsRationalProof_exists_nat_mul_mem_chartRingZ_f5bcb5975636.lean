-- Prove2me | Theorems.hex_d8.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRationalProof_exists_nat_mul_mem_chartRingZ_f5bcb5975636
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRationalProof_exists_nat_mul_mem_chartRingZ_f5bcb5975636
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:24:32.97014+00:00
-- url     : https://prove2.me/theorems/d87bab37-0865-5d8b-ae7c-4c14d58b2704
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Rational Proof exists nat mul mem chart Ring Z f5bcb5975636: P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Rational Proo
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Rational Proof exists nat mul mem chart Ring Z f5bcb5975636 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Rational Proof exists nat mul mem chart Ring Z f5bcb5975636 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNmSectionsRational.lean#L90-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNmSectionsRational.lean#L90-L103

import Mathlib
import Definitions.hex_66.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNmSectionsRational
import Definitions.hex_ca.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNmSectionsRational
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.NmSectionsRationalProof
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRationalProof_exists_nat_mul_mem_chartRingZ_f5bcb5975636 [CharZero Ω] (y : (Σ k, ι k) → Ω) (hbir : Birational y)
    (hnorm : KH.NormalGenericFibre y) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {x : Ω}
    (hx : x ∈ integralClosure (chartRingZ y c) Ω) :
    ∃ n : ℕ, 1 ≤ n ∧ (n : Ω) * x ∈ chartRingZ y c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NmSectionsRationalProof».«exists_nat_mul_mem_chartRingZ» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRationalProof_exists_nat_mul_mem_chartRingZ_f5bcb5975636
