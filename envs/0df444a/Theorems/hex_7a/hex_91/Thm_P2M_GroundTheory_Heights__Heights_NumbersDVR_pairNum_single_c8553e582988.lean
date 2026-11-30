-- Prove2me | Theorems.hex_7a.hex_91.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_pairNum_single_c8553e582988
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_pairNum_single_c8553e582988
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:56:40.886274+00:00
-- url     : https://prove2.me/theorems/7a91e293-66ad-41d7-92aa-5fd9fcbee25e
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR pair Num single c8553e582988: P2 M Ground Theory Heights  Heights Numbers DVR pair Num single c8553e582988
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR pair Num single c8553e582988 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR pair Num single c8553e582988 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L289-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L289-L299

import Mathlib
import Definitions.hex_fd.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCut
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_34.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairCocycle
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumSectionCut
import Definitions.hex_13.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutTools
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial GenericProjClosureDivisor
noncomputable section
variable {K : Type} [DecidableEq K] {ι : K → Type} {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O]
variable [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_pairNum_single_c8553e582988 {P : Ideal (MRing ι O)} {r : ℕ} (z z' : Fin r → K → ℤ) (F G : Fin r → MRing ι O)
    (j : Fin r) (H : MvPolynomial (Fin r ⊕ Fin r) ℤ) (Q : List (K → ℤ)) :
    pairNum P z z' F G (Pi.single j H) Q = cycEval (fun W => classNum (Sum.elim z z') H Q W) (ratDiv P (F j) (G j)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«pairNum_single» := P2M_GroundTheory_Heights__Heights_NumbersDVR_pairNum_single_c8553e582988
