-- Prove2me | Theorems.hex_84.hex_31.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_SpreadBundle_along_congr_9fcdd63cf84e
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_SpreadBundle_along_congr_9fcdd63cf84e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:29:52.16825+00:00
-- url     : https://prove2.me/theorems/84315dec-bf95-490a-bcba-6f371506647a
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Spread Bundle along congr 9fcdd63cf84e: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Spread Bundle
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Spread Bundle along congr 9fcdd63cf84e construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Spread Bundle along congr 9fcdd63cf84e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/NonemptyPullbackIsoIff.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/NonemptyPullbackIsoIff.lean#L48-L52

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_4d.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_IsIsoPullbackObjUnitToUnit
import Definitions.hex_24.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_NonemptyPullbackIsoIff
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
open CategoryTheory Opposite AlgebraicGeometry Limits TopologicalSpace
noncomputable section
universe u

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_SpreadBundle_along_congr_9fcdd63cf84e (X : Scheme.{0}) (p : Nat.Primes)
    {g g' : Spec (.of (ZLoc p)) ⟶ Spec (.of ℤ)} (h : g = g') :
    SpreadBundle.Along X p g ↔ SpreadBundle.Along X p g' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Model».«SpreadBundle».«along_congr» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_SpreadBundle_along_congr_9fcdd63cf84e
