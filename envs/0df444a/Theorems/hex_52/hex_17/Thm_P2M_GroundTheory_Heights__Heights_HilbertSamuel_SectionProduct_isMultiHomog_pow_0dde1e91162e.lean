-- Prove2me | Theorems.hex_52.hex_17.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionProduct_isMultiHomog_pow_0dde1e91162e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionProduct_isMultiHomog_pow_0dde1e91162e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:26:04.170644+00:00
-- url     : https://prove2.me/theorems/521700f8-fb05-55c4-974b-c844d4eedf13
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Product is Multi Homog pow 0dde1e91162e: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Product is Multi Homog pow 0dde1e91162e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Product is Multi Homog pow 0dde1e91162e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Product is Multi Homog pow 0dde1e91162e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionProduct.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionProduct.lean#L18-L28

import Mathlib
import Definitions.hex_6b.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionProduct
import Definitions.hex_91.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBoundedMul
import Definitions.hex_39.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionProduct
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionProduct
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionProduct_isMultiHomog_pow_0dde1e91162e {g : MRing ι} {d : K → ℕ} (hg : IsMultiHomog g d) (j : ℕ) :
    IsMultiHomog (g ^ j) (j • d) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionProduct».«isMultiHomog_pow» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionProduct_isMultiHomog_pow_0dde1e91162e
