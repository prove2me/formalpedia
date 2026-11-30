-- Prove2me | Theorems.hex_d5.hex_49.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRationalProof_chartRingZ_le_0f2b2aefed57
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRationalProof_chartRingZ_le_0f2b2aefed57
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:19:51.852546+00:00
-- url     : https://prove2.me/theorems/d5498a28-0476-5045-ba1e-26fdec452cbc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Rational Proof chart Ring Z le 0f2b2aefed57: P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Rational Proof chart Ring Z l
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Rational Proof chart Ring Z le 0f2b2aefed57 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Rational Proof chart Ring Z le 0f2b2aefed57 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNmSectionsRational.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNmSectionsRational.lean#L33-L40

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
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRationalProof_chartRingZ_le_0f2b2aefed57 [CharZero Ω] (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) :
    (chartRingZ y c : Set Ω) ⊆
      Algebra.adjoin ℚ (Set.range fun p : Σ k, ι k => y p / y ⟨p.1, c p.1⟩) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NmSectionsRationalProof».«chartRingZ_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRationalProof_chartRingZ_le_0f2b2aefed57
