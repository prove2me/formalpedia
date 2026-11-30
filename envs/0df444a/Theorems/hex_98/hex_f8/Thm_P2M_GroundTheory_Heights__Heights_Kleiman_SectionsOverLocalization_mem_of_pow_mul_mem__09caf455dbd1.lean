-- Prove2me | Theorems.hex_98.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_of_pow_mul_mem__09caf455dbd1
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_of_pow_mul_mem__09caf455dbd1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:37:01.440329+00:00
-- url     : https://prove2.me/theorems/98f86495-3178-52c5-9a9d-3238b90f412e
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem of pow mul mem  09caf455dbd1: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem of pow mul mem  09ca
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem of pow mul mem  09caf455dbd1 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem of pow mul mem  09caf455dbd1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L186-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L186-L206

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
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_of_pow_mul_mem__09caf455dbd1 (A : Subalgebra S Ω) (M : Submodule A Ω) {m : ℕ} (e : Fin m → A)
    (he : ∑ c, e c = 1) (t : Ω) (h : ∀ c, ∃ K : ℕ, (e c : Ω) ^ K * t ∈ M) : t ∈ M := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mem_of_pow_mul_mem'» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_of_pow_mul_mem__09caf455dbd1
