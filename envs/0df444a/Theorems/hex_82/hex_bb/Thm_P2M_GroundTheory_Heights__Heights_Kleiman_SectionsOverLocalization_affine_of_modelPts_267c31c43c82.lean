-- Prove2me | Theorems.hex_82.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_affine_of_modelPts_267c31c43c82
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_affine_of_modelPts_267c31c43c82
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:36:43.888647+00:00
-- url     : https://prove2.me/theorems/82bb4a60-5cdc-4823-aa8a-e9b41ebe0ffb
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization affine of model Pts 267c31c43c82: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization affine of model Pts 267c
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization affine of model Pts 267c31c43c82 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization affine of model Pts 267c31c43c82 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L643-L731
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L643-L731

import Mathlib
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_e2.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosedLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_fd.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsAmpleBaseLocalizationEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_affine_of_modelPts_267c31c43c82 (Q : Kleiman.LineBundle S x) {r : ℕ} (x' : Fin (r + 1) → Ω)
    (hsecs : ∀ l, x' l ∈ Q.secs)
    (hpts : IndefiniteRowSideFullHecke.Kleiman2.modelPts S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') =
      IndefiniteRowSideFullHecke.Kleiman2.modelPts S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x))
    (j : Fin (r + 1)) (hj : x' j ≠ 0) :
    ∃ (K : ℕ) (a b : Fin K → Ω) (J : Fin K → Kleiman.Chart x),
      (∀ k, a k ∈ Kleiman.ampleRing Q.toSubSystem 1 (x' j)) ∧
      (∀ k, b k ∈ Kleiman.ampleRing Q.toSubSystem 1 (x' j)) ∧
      ∑ k, a k * b k = 1 ∧ ∀ (k : Fin K) (I : Kleiman.Chart x), ∃ e : ℕ,
        b k ^ e * (Kleiman.xProd I ^ (J k).1.card / Kleiman.xProd (J k) ^ I.1.card) ∈
          Kleiman.ampleChart Q.toSubSystem 1 (x' j) I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«affine_of_modelPts» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_affine_of_modelPts_267c31c43c82
