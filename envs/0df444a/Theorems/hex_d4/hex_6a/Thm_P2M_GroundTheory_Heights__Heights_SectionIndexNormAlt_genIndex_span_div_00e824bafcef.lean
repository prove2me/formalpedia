-- Prove2me | Theorems.hex_d4.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_SectionIndexNormAlt_genIndex_span_div_00e824bafcef
-- name    : P2M_GroundTheory_Heights__Heights_SectionIndexNormAlt_genIndex_span_div_00e824bafcef
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:35:34.420431+00:00
-- url     : https://prove2.me/theorems/d46ad1d6-679d-5792-a40e-066dcc18f7b1
-- title:
--   P2 M Ground Theory Heights  Heights Section Index Norm Alt gen Index span div 00e824bafcef: P2 M Ground Theory Heights  Heights Section Index Norm Alt gen Index span div 00e824bafcef
-- statement:
--   The P2 M Ground Theory Heights  Heights Section Index Norm Alt gen Index span div 00e824bafcef construction uses the P2 M Ground Theory Heights  Heights Section Index Norm Alt gen Index span div 00e824bafcef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PSectionIndexNorm.lean#L90-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PSectionIndexNorm.lean#L90-L110

import Mathlib
import Definitions.hex_a6.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsPointVertRSteps
import Definitions.hex_20.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsInvertibleIdealIndex
import Definitions.hex_ae.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLineIndex
import Definitions.hex_a5.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinesLineDegree
import Definitions.hex_6f.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FieldChange
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_e2.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PSectionIndexNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.SectionIndexNormAlt
variable {T : Type} {K' : Type} [Field K'] {y : (Σ _ : Unit, T) → K'}

theorem P2M_GroundTheory_Heights__Heights_SectionIndexNormAlt_genIndex_span_div_00e824bafcef [NumberField K'] [Fintype T] (hy : y ≠ 0) {x : K'} (hx : x ≠ 0) :
    genIndex (Submodule.span (𝓞 K') (Set.range fun p => y p / x)).toAddSubgroup
        (1 : Submodule (𝓞 K') K').toAddSubgroup =
      genIndex (Submodule.span (𝓞 K') (Set.range y)).toAddSubgroup (1 : Submodule (𝓞 K') K').toAddSubgroup *
        |((Algebra.norm ℚ x : ℚ) : ℝ)| := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionIndexNormAlt».«genIndex_span_div» := P2M_GroundTheory_Heights__Heights_SectionIndexNormAlt_genIndex_span_div_00e824bafcef
