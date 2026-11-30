-- Prove2me | Theorems.hex_56.hex_27.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeSection_cutForms_indep_8bdf2003b03c
-- name    : P2M_GroundTheory_Heights__Heights_LinearPrimeSection_cutForms_indep_8bdf2003b03c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:41:49.009239+00:00
-- url     : https://prove2.me/theorems/5627e27c-c7f6-58b5-ad30-5e2d3e1aac36
-- title:
--   P2 M Ground Theory Heights  Heights Linear Prime Section cut Forms indep 8bdf2003b03c: P2 M Ground Theory Heights  Heights Linear Prime Section cut Forms indep 8bdf2003b03c
-- statement:
--   The P2 M Ground Theory Heights  Heights Linear Prime Section cut Forms indep 8bdf2003b03c construction uses the P2 M Ground Theory Heights  Heights Linear Prime Section cut Forms indep 8bdf2003b03c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeCut.lean#L204-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeCut.lean#L204-L220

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
omit [Fintype T]

theorem P2M_GroundTheory_Heights__Heights_LinearPrimeSection_cutForms_indep_8bdf2003b03c {n : ℕ} (M : T → Fin (n + 2) → k) (hM : LinFormsIndep M) (c : T) (j₀ : Fin (n + 2)) :
    LinFormsIndep (cutForms M c j₀) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LinearPrimeSection».«cutForms_indep» := P2M_GroundTheory_Heights__Heights_LinearPrimeSection_cutForms_indep_8bdf2003b03c
