-- Prove2me | Theorems.hex_4a.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_faithful_pullback_of_isIso_890073f52725
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_faithful_pullback_of_isIso_890073f52725
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:29:56.04999+00:00
-- url     : https://prove2.me/theorems/4a6e2609-d37c-59ca-8ccb-61f0da051bda
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model faithful pullback of is Iso 890073f52725: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model faithful pul
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model faithful pullback of is Iso 890073f52725 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model faithful pullback of is Iso 890073f52725 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/GlueBundlesSecondOfFirst.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/GlueBundlesSecondOfFirst.lean#L34-L38

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_4d.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_IsIsoPullbackObjUnitToUnit
import Definitions.hex_a8.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_GlueBundlesSecondOfFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
variable {A B C D : Scheme.{0}}

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_faithful_pullback_of_isIso_890073f52725 (ψ : A ⟶ B) [IsIso ψ] :
    (Scheme.Modules.pullback ψ).Faithful := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Model».«faithful_pullback_of_isIso» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_faithful_pullback_of_isIso_890073f52725
