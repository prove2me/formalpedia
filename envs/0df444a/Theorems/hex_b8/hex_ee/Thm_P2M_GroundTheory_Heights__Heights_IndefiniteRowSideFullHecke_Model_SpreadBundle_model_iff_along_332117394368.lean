-- Prove2me | Theorems.hex_b8.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_SpreadBundle_model_iff_along_332117394368
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_SpreadBundle_model_iff_along_332117394368
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:30:02.099814+00:00
-- url     : https://prove2.me/theorems/b8eeba21-1b48-5bbb-8d37-c184bfcace05
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Spread Bundle model iff along 332117394368: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Spread Bun
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Spread Bundle model iff along 332117394368 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Spread Bundle model iff along 332117394368 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/NonemptyPullbackIsoIff.lean#L54-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/NonemptyPullbackIsoIff.lean#L54-L76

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

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_SpreadBundle_model_iff_along_332117394368 (X : Scheme.{0}) (p : Nat.Primes) :
    (∀ E : (GroundTheory.Heights₂.Heights.Model.baseChange (toSpecZ X) (ZLoc p)).Modules,
      GroundTheory.Heights₂.Heights.Model.IsVectorBundle E →
      ∃ m : ℕ, 0 < m ∧ ¬ (p : ℕ) ∣ m ∧ ∀ n : ℕ, m ∣ n → ∀ hn : ¬ ((p : ℕ) : ℤ) ∣ (n : ℤ),
        ∃ E' : (GroundTheory.Heights₂.Heights.Model.invOpen (toSpecZ X) n : Scheme.{0}).Modules,
          GroundTheory.Heights₂.Heights.Model.IsVectorBundle E' ∧
          Nonempty ((Scheme.Modules.pullback (GroundTheory.Heights₂.Heights.Model.toInvOpen (toSpecZ X)
            (ZLoc p) n (GroundTheory.Heights₂.Heights.Model.isUnit_intCast_zLoc p n hn))).obj E' ≅ E)) ↔
      SpreadBundle.Along X p (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZLoc p)))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Model».«SpreadBundle».«model_iff_along» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_SpreadBundle_model_iff_along_332117394368
