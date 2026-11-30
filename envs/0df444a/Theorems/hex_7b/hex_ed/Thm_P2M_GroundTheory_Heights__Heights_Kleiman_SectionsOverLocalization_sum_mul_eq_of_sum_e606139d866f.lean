-- Prove2me | Theorems.hex_7b.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sum_mul_eq_of_sum_e606139d866f
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sum_mul_eq_of_sum_e606139d866f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:20:41.987305+00:00
-- url     : https://prove2.me/theorems/7bed086a-6c73-5a94-84f1-26562da79d14
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sum mul eq of sum e606139d866f: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sum mul eq of sum e606139d
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sum mul eq of sum e606139d866f construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sum mul eq of sum e606139d866f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L408-L419
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L408-L419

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sum_mul_eq_of_sum_e606139d866f {n : ℤ} {m' : ℕ} {u x' : Fin m' → Ω} {a b : Ω} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∑ l, u l * (x' l * (a ^ n * b ^ (-1 : ℤ))) = 1) : ∑ l, u l * x' l = a ^ (-n) * b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«sum_mul_eq_of_sum» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sum_mul_eq_of_sum_e606139d866f
