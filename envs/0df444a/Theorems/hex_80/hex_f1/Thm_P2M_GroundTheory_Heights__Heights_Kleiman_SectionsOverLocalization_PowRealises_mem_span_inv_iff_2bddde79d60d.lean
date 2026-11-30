-- Prove2me | Theorems.hex_80.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PowRealises_mem_span_inv_iff_2bddde79d60d
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PowRealises_mem_span_inv_iff_2bddde79d60d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:01:27.31981+00:00
-- url     : https://prove2.me/theorems/80f17f2d-f618-52b9-be62-bd48637a1ca5
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pow Realises mem span inv iff 2bddde79d60d: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pow Realises m
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pow Realises mem span inv iff 2bddde79d60d construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pow Realises mem span inv iff 2bddde79d60d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistModNatMul.lean#L65-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistModNatMul.lean#L65-L75

import Mathlib
import Definitions.hex_b8.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestTer
import Definitions.hex_1b.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherRest
import Definitions.hex_7d.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailTail
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_db.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistModNatMul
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
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
variable {F : Type} [Field F] {Ω : Type} [Field Ω] [Algebra F Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PowRealises_mem_span_inv_iff_2bddde79d60d (A : Subalgebra F Ω) {u z : Ω} (hu : u ≠ 0) :
    z ∈ Submodule.span A {u⁻¹} ↔ z * u ∈ A := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«PowRealises».«mem_span_inv_iff» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PowRealises_mem_span_inv_iff_2bddde79d60d
