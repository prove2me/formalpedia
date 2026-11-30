-- Prove2me | Theorems.hex_9d.hex_78.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_genLead_det_ne_zero_52410e766557
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_genLead_det_ne_zero_52410e766557
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:22:18.122341+00:00
-- url     : https://prove2.me/theorems/9d78cefb-0473-40d3-b1da-761c315bf878
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass gen Lead det ne zero 52410e766557: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass gen Lead det ne zero 5241
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass gen Lead det ne zero 52410e766557 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass gen Lead det ne zero 52410e766557 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagImageGrass.lean#L116-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagImageGrass.lean#L116-L132

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_53.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ImageCoord
import Definitions.hex_97.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagImageGrass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 Matrix
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagImageGrass
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (hN : j + (N - j) = N)

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_genLead_det_ne_zero_52410e766557 (τ : Ψ) : (genLead Ψ N j hN τ).det ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagImageGrass».«genLead_det_ne_zero» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_genLead_det_ne_zero_52410e766557
