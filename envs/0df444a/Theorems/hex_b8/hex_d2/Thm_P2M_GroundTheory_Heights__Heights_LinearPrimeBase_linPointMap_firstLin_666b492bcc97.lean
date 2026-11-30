-- Prove2me | Theorems.hex_b8.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeBase_linPointMap_firstLin_666b492bcc97
-- name    : P2M_GroundTheory_Heights__Heights_LinearPrimeBase_linPointMap_firstLin_666b492bcc97
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:04:22.0425+00:00
-- url     : https://prove2.me/theorems/b8d2a222-fa5b-53c7-9faa-7cc95c6b8d0e
-- title:
--   P2 M Ground Theory Heights  Heights Linear Prime Base lin Point Map first Lin 666b492bcc97: P2 M Ground Theory Heights  Heights Linear Prime Base lin Point Map first Lin 666b492bcc97
-- statement:
--   The P2 M Ground Theory Heights  Heights Linear Prime Base lin Point Map first Lin 666b492bcc97 construction uses the P2 M Ground Theory Heights  Heights Linear Prime Base lin Point Map first Lin 666b492bcc97 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeBase.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeBase.lean#L17-L19

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_95.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeBase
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
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.LinearPrimeBase
variable {T : Type} [Fintype T] {k : Type} [Field k]

theorem P2M_GroundTheory_Heights__Heights_LinearPrimeBase_linPointMap_firstLin_666b492bcc97 (α : T → k) (M : T → Fin 1 → k) (n : T → ℤ) :
    linPointMap α M (firstLin n) = C (∑ t, n t • α t) * X none := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LinearPrimeBase».«linPointMap_firstLin» := P2M_GroundTheory_Heights__Heights_LinearPrimeBase_linPointMap_firstLin_666b492bcc97
