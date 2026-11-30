-- Prove2me | Theorems.hex_78.hex_58.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormMax_isMultiHomog_mul_88c2826f5004
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormMax_isMultiHomog_mul_88c2826f5004
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:14:45.878556+00:00
-- url     : https://prove2.me/theorems/78589a0e-863a-5b98-9ef5-bb4e8f46ef1c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Max is Multi Homog mul 88c2826f5004: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Max is Multi Homog mul 88c2826f5004
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Max is Multi Homog mul 88c2826f5004 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Max is Multi Homog mul 88c2826f5004 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreNormMax.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreNormMax.lean#L20-L25

import Mathlib
import Definitions.hex_74.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormMax
import Definitions.hex_2a.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormPullback
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_ad.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedG
import Definitions.hex_2a.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreNormMax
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormMax
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormMax_isMultiHomog_mul_88c2826f5004 {f g : MRing ι} {a b : K → ℕ} (hf : IsMultiHomog f a) (hg : IsMultiHomog g b) :
    IsMultiHomog (f * g) (a + b) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreNormMax».«isMultiHomog_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormMax_isMultiHomog_mul_88c2826f5004
