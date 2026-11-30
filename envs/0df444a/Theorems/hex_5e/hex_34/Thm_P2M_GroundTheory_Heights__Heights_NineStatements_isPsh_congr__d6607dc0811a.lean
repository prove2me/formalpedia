-- Prove2me | Theorems.hex_5e.hex_34.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_isPsh_congr__d6607dc0811a
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_isPsh_congr__d6607dc0811a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:45:33.053272+00:00
-- url     : https://prove2.me/theorems/5e349bf4-d046-5c8c-9b74-d511aed2341e
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements is Psh congr  d6607dc0811a: P2 M Ground Theory Heights  Heights Nine Statements is Psh congr  d6607dc0811a
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements is Psh congr  d6607dc0811a construction uses the P2 M Ground Theory Heights  Heights Nine Statements is Psh congr  d6607dc0811a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PhiISemipositive.lean#L102-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PhiISemipositive.lean#L102-L114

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
variable {d : ℕ}

theorem P2M_GroundTheory_Heights__Heights_NineStatements_isPsh_congr__d6607dc0811a {U : Set (Fin d → ℂ)} {φ ψ : (Fin d → ℂ) → ℝ} (h : Set.EqOn φ ψ U)
    (hφ : IsPsh U φ) : IsPsh U ψ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«isPsh_congr'» := P2M_GroundTheory_Heights__Heights_NineStatements_isPsh_congr__d6607dc0811a
