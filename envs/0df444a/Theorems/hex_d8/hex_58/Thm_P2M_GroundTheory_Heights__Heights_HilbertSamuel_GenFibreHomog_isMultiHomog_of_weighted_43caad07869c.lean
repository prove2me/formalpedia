-- Prove2me | Theorems.hex_d8.hex_58.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenFibreHomog_isMultiHomog_of_weighted_43caad07869c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenFibreHomog_isMultiHomog_of_weighted_43caad07869c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:16:08.5663+00:00
-- url     : https://prove2.me/theorems/d8585f43-b89b-4552-b3d4-da96a8da07ec
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Fibre Homog is Multi Homog of weighted 43caad07869c: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Fibre Homog is Multi Homog of weighte
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Fibre Homog is Multi Homog of weighted 43caad07869c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Fibre Homog is Multi Homog of weighted 43caad07869c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenFibreHomog.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenFibreHomog.lean#L20-L23

import Mathlib
import Definitions.hex_ed.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenFibreHomog
import Definitions.hex_16.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenFibreHomog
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenFibreHomog
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenFibreHomog_isMultiHomog_of_weighted_43caad07869c {f : MRing ι} {b : K → ℕ}
    (hf : IsWeightedHomogeneous (NumbersDVR.blockWeight ι) f b) : IsMultiHomog f b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenFibreHomog».«isMultiHomog_of_weighted» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenFibreHomog_isMultiHomog_of_weighted_43caad07869c
