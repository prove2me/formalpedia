-- Prove2me | Theorems.hex_cc.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_span_of_div_mem_c2c12c00d66a
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_span_of_div_mem_c2c12c00d66a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:18:49.368124+00:00
-- url     : https://prove2.me/theorems/ccc27bb4-ca78-5de3-9d1c-dfeffd8d8de9
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem span of div mem c2c12c00d66a: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem span of div mem c2c1
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem span of div mem c2c12c00d66a construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem span of div mem c2c12c00d66a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsGraphGenTwistBundleZero.lean#L46-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsGraphGenTwistBundleZero.lean#L46-L121

import Mathlib
import Definitions.hex_2e.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AlgebraMapMemChartRingLine
import Definitions.hex_4d.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_EqZeroOrIsHomogeneousOfMemPolyPiece
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_bf.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsGraphGenTwistBundleZero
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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_span_of_div_mem_c2c12c00d66a (A : Subalgebra S Ω) (Q' : Submodule A Ω) {m : ℕ} (g : Fin m → Ω)
    (hQQ : Submodule.span A (Set.range g) * Q' = 1) (R : Fin m → Subalgebra S Ω)
    (hR : ∀ j, g j ≠ 0 → R j ≤ Algebra.adjoin S ((A : Set Ω) ∪ Set.range fun b => g b / g j))
    (t : Ω) (ht : ∀ j, g j ≠ 0 → t / g j ∈ R j) : t ∈ Submodule.span A (Set.range g) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mem_span_of_div_mem» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_span_of_div_mem_c2c12c00d66a
