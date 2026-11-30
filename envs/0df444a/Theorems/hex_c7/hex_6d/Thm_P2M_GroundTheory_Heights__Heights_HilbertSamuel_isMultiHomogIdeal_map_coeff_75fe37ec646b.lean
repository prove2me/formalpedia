-- Prove2me | Theorems.hex_c7.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isMultiHomogIdeal_map_coeff_75fe37ec646b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_isMultiHomogIdeal_map_coeff_75fe37ec646b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:17:05.154584+00:00
-- url     : https://prove2.me/theorems/c76d740e-54f7-57c8-ab8c-d8d5bb5858ec
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel is Multi Homog Ideal map coeff 75fe37ec646b: P2 M Ground Theory Heights  Heights Hilbert Samuel is Multi Homog Ideal map coeff 75fe37ec646b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel is Multi Homog Ideal map coeff 75fe37ec646b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel is Multi Homog Ideal map coeff 75fe37ec646b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPerturb.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPerturb.lean#L13-L20

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_e6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturb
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
variable {K : Type} {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_isMultiHomogIdeal_map_coeff_75fe37ec646b {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    {P : Ideal (MRingOver R ι)} (hP : IsMultiHomogIdeal P) :
    IsMultiHomogIdeal (P.map (MvPolynomial.map φ : MRingOver R ι →+* MRingOver S ι)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«isMultiHomogIdeal_map_coeff» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_isMultiHomogIdeal_map_coeff_75fe37ec646b
