-- Prove2me | Theorems.hex_54.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isMultiHomog_mul_50a9cdf7986e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isMultiHomog_mul_50a9cdf7986e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:10:29.051619+00:00
-- url     : https://prove2.me/theorems/546de09b-d501-5748-afa3-9be89c8aa7e1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero is Multi Homog mul 50a9cdf7986e: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero is Multi Homog mul
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero is Multi Homog mul 50a9cdf7986e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero is Multi Homog mul 50a9cdf7986e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionsNonzero.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionsNonzero.lean#L17-L23

import Mathlib
import Definitions.hex_93.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionsNonzero
import Definitions.hex_24.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionsNonzero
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallSectionsNonzero
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isMultiHomog_mul_50a9cdf7986e {g h : MRing ι} {a b : K → ℕ} (hg : IsMultiHomog g a)
    (hh : IsMultiHomog h b) : IsMultiHomog (g * h) (a + b) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallSectionsNonzero».«isMultiHomog_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isMultiHomog_mul_50a9cdf7986e
