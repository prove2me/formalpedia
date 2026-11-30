-- Prove2me | Theorems.hex_9c.hex_01.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_generates_of_generatesOver_ffd0c951ad22
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_generates_of_generatesOver_ffd0c951ad22
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:33:30.41966+00:00
-- url     : https://prove2.me/theorems/9c01d79b-14e9-5894-909c-bfa98efdd1fa
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization generates of generates Over ffd0c951ad22: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization generates of gen
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization generates of generates Over ffd0c951ad22 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization generates of generates Over ffd0c951ad22 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L519-L550
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L519-L550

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_generates_of_generatesOver_ffd0c951ad22 (Q : Kleiman.LineBundle S x) (n : ℤ) {m : ℕ} (s : Fin m → Ω)
    (hgen : IsGraphGen Q n s) {n' : ℕ} (x' : Fin n' → Ω)
    (hgo : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.GeneratesOver S (graphVec x s) (graphDeg n) x')
    (hsecs : ∀ l, x' l ∈ Q.secs) (I : Kleiman.Chart x) :
    Submodule.span (Kleiman.chartRing S x I) (Set.range x') = Q.sub I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«generates_of_generatesOver» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_generates_of_generatesOver_ffd0c951ad22
