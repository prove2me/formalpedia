-- Prove2me | Theorems.hex_7e.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_det_gramVec_sum_3539d07d5851
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_det_gramVec_sum_3539d07d5851
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:45:36.720917+00:00
-- url     : https://prove2.me/theorems/7ecca315-cbdd-5a08-9510-d768d63a6166
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements det gram Vec sum 3539d07d5851: P2 M Ground Theory Heights  Heights Nine Statements det gram Vec sum 3539d07d5851
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements det gram Vec sum 3539d07d5851 construction uses the P2 M Ground Theory Heights  Heights Nine Statements det gram Vec sum 3539d07d5851 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PhiISemipositive.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PhiISemipositive.lean#L53-L56

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_8d.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightsNormal
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_cc.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PhiISemipositive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree Metric
open ReciprocityTheory.AnForm.A (IsPsh)
open scoped Matrix ComplexOrder
variable {k : ℕ}
variable {ρ m : Type} [Fintype ρ] [Fintype m]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_det_gramVec_sum_3539d07d5851 [DecidableEq ρ] [DecidableEq m] (v : ρ → Fin k → ℂ) (u : m → Fin k → ℂ) (hv : IsUnit (gramVec v).det) :
    (gramVec (Sum.elim v u)).det = (gramVec v).det * (quotGram v u).det := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«det_gramVec_sum» := P2M_GroundTheory_Heights__Heights_NineStatements_det_gramVec_sum_3539d07d5851
