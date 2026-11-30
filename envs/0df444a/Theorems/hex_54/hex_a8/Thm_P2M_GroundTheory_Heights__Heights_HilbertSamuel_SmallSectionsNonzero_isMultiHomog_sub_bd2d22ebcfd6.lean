-- Prove2me | Theorems.hex_54.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isMultiHomog_sub_bd2d22ebcfd6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isMultiHomog_sub_bd2d22ebcfd6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:17:43.350213+00:00
-- url     : https://prove2.me/theorems/54a842ab-cc2a-5b90-b5e1-2419e8493806
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero is Multi Homog sub bd2d22ebcfd6: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero is Multi Homog sub
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero is Multi Homog sub bd2d22ebcfd6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero is Multi Homog sub bd2d22ebcfd6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionsNonzero.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionsNonzero.lean#L27-L33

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isMultiHomog_sub_bd2d22ebcfd6 {g h : MRing ι} {d : K → ℕ} (hg : IsMultiHomog g d)
    (hh : IsMultiHomog h d) : IsMultiHomog (g - h) d := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallSectionsNonzero».«isMultiHomog_sub» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isMultiHomog_sub_bd2d22ebcfd6
