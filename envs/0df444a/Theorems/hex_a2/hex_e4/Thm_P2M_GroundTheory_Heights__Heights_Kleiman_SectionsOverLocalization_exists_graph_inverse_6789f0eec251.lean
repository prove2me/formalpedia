-- Prove2me | Theorems.hex_a2.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_graph_inverse_6789f0eec251
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_graph_inverse_6789f0eec251
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:08:13.679128+00:00
-- url     : https://prove2.me/theorems/a2e4eff1-6dc6-58dd-8b3a-bacc2b1722a1
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists graph inverse 6789f0eec251: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists graph inverse 67
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists graph inverse 6789f0eec251 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists graph inverse 6789f0eec251 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsSumEqOneOfMulEqOne.lean#L182-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsSumEqOneOfMulEqOne.lean#L182-L191

import Mathlib
import Definitions.hex_2a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraTer
import Definitions.hex_d8.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemClosureOfMemChartRing
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N m : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_graph_inverse_6789f0eec251 (Q : Kleiman.LineBundle S x) (n : ℤ) (s : Fin m → Ω) (hgen : IsGraphGen Q n s)
    {i : Fin (N + 1)} (hi : x i ≠ 0) :
    ∃ w : Fin m → Ω, (∀ a b, x i ^ (-n) * s a * w b ∈ chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) (fun _ => i)) ∧
      ∑ b, x i ^ (-n) * s b * w b = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«exists_graph_inverse» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_graph_inverse_6789f0eec251
