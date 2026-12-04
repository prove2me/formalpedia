-- Prove2me | Theorems.hex_4e.hex_af.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagFibreMoment_fibreMomentPoly_eq_f9464c0e6e97
-- name    : P2M_GroundTheory_Heights__Heights_Inter_DiagFibreMoment_fibreMomentPoly_eq_f9464c0e6e97
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:28:14.320053+00:00
-- url     : https://prove2.me/theorems/4eafcfab-7c24-54fc-bf4b-aef18ed94c6c
-- title:
--   P2 M Ground Theory Heights  Heights Inter Diag Fibre Moment fibre Moment Poly eq f9464c0e6e97: P2 M Ground Theory Heights  Heights Inter Diag Fibre Moment fibre Moment Poly eq f9464c0e6e97
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Diag Fibre Moment fibre Moment Poly eq f9464c0e6e97 construction uses the P2 M Ground Theory Heights  Heights Inter Diag Fibre Moment fibre Moment Poly eq f9464c0e6e97 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDiagFibreMoment.lean#L68-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDiagFibreMoment.lean#L68-L71

import Mathlib
import Definitions.hex_48.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFibreLocal
import Definitions.hex_9d.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StDiagFibreMoment
import Definitions.hex_cf.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StDiagFibreFubini
import Definitions.hex_0a.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDiagFibreMoment
import Theorems.hex_6a.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_fibreMomentPoly_eq_7206128ce555

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MeasureTheory MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.DiagFibreMoment

theorem P2M_GroundTheory_Heights__Heights_Inter_DiagFibreMoment_fibreMomentPoly_eq_f9464c0e6e97 (k : ℕ) :
    fibreMomentPoly k = C (-kappa k) * (∑ i, X i ^ 2) ^ (k - 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«DiagFibreMoment».«fibreMomentPoly_eq» := P2M_GroundTheory_Heights__Heights_Inter_DiagFibreMoment_fibreMomentPoly_eq_f9464c0e6e97
