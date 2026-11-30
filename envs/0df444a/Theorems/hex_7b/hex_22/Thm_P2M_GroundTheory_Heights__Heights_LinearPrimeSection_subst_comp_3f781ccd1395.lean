-- Prove2me | Theorems.hex_7b.hex_22.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeSection_subst_comp_3f781ccd1395
-- name    : P2M_GroundTheory_Heights__Heights_LinearPrimeSection_subst_comp_3f781ccd1395
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:03:18.247855+00:00
-- url     : https://prove2.me/theorems/7b22fd99-39e3-548d-be7a-c490b0a1e96f
-- title:
--   P2 M Ground Theory Heights  Heights Linear Prime Section subst comp 3f781ccd1395: P2 M Ground Theory Heights  Heights Linear Prime Section subst comp 3f781ccd1395
-- statement:
--   The P2 M Ground Theory Heights  Heights Linear Prime Section subst comp 3f781ccd1395 construction uses the P2 M Ground Theory Heights  Heights Linear Prime Section subst comp 3f781ccd1395 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeCut.lean#L41-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeCut.lean#L41-L51

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_d1.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeCut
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
open GroundTheory.Heights₂.Heights.LinearPrimeSection
variable {T : Type} [Fintype T] {k : Type} [Field k]

theorem P2M_GroundTheory_Heights__Heights_LinearPrimeSection_subst_comp_3f781ccd1395 {n : ℕ} (α : T → k) (M : T → Fin (n + 2) → k) (c : T) (j₀ : Fin (n + 2)) :
    (subst M c j₀).toRingHom.comp (linPointMap α M) = linPointMap α (cutForms M c j₀) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LinearPrimeSection».«subst_comp» := P2M_GroundTheory_Heights__Heights_LinearPrimeSection_subst_comp_3f781ccd1395
