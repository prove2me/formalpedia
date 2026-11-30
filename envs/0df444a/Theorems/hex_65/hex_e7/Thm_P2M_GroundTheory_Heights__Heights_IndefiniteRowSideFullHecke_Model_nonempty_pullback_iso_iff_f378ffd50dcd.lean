-- Prove2me | Theorems.hex_65.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_nonempty_pullback_iso_iff_f378ffd50dcd
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_nonempty_pullback_iso_iff_f378ffd50dcd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:29:56.451672+00:00
-- url     : https://prove2.me/theorems/65e75cdf-26a2-54a8-8f5e-1c139f03b1a1
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model nonempty pullback iso iff f378ffd50dcd: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model nonempty pullb
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model nonempty pullback iso iff f378ffd50dcd construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model nonempty pullback iso iff f378ffd50dcd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/NonemptyPullbackIsoIff.lean#L14-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/NonemptyPullbackIsoIff.lean#L14-L38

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

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_nonempty_pullback_iso_iff_f378ffd50dcd {W X : Scheme.{u}} (q : W ⟶ X) (U : X.Opens)
    (a : W ⟶ U.toScheme) (ha : a ≫ U.ι = q) (E' : U.toScheme.Modules) (E : W.Modules) :
    Nonempty ((Scheme.Modules.pullback a).obj E' ≅ E) ↔
      Nonempty ((Scheme.Modules.pullback (q ∣_ U)).obj E' ≅
        (Scheme.Modules.pullback (q ⁻¹ᵁ U).ι).obj E) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Model».«nonempty_pullback_iso_iff» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_nonempty_pullback_iso_iff_f378ffd50dcd
