-- Prove2me | Theorems.hex_70.hex_f9.Thm_PositivityTheory_HtPt_KtwS_SectionsOverLocalization_affine_of_modelPts
-- name    : PositivityTheory.HtPt.KtwS.SectionsOverLocalization.affine_of_modelPts
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:07:17.165739+00:00
-- url     : https://prove2.me/theorems/70f986c6-1e45-58ec-989f-bae72c3a6bb3
-- title:
--   Sections Over Localization: affine of model Pts
-- statement:
--   The Sections Over Localization construction uses the affine of model Pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsAmpleBaseLocalizationEq.lean#L639-L727
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsAmpleBaseLocalizationEq.lean#L639-L727

import Mathlib
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_e2.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosedLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_5a.hex_8c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsAmpleBaseLocalizationEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.KtwS PositivityTheory.HtPt.KtwS.SectionsOverLocalization
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}

theorem PositivityTheory.HtPt.KtwS.SectionsOverLocalization.affine_of_modelPts (Q : Kleiman.LineBundle S x) {r : ℕ} (x' : Fin (r + 1) → Ω)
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
