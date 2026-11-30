-- Prove2me | Theorems.hex_74.hex_e4.Thm_GroundTheory_Automorphic_AutomorphicForm_isAddFundamentalDomain_unipFundamentalDomain
-- name    : GroundTheory.Automorphic.AutomorphicForm.isAddFundamentalDomain_unipFundamentalDomain
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:18:59.615109+00:00
-- url     : https://prove2.me/theorems/74e4ae17-6759-5ef2-a8f1-25b0d84b77f0
-- title:
--   Automorphic Form: is Add Fundamental Domain unip Fundamental Domain
-- statement:
--   The Automorphic Form construction uses the is Add Fundamental Domain unip Fundamental Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/ConstantTerm.lean#L127-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/ConstantTerm.lean#L127-L146

import Mathlib
import Definitions.hex_6f.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Uniform
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n r : ℕ}
variable (K n r)
variable {K n r}

theorem GroundTheory.Automorphic.AutomorphicForm.isAddFundamentalDomain_unipFundamentalDomain :
    IsAddFundamentalDomain (unipLattice K n r) (unipFundamentalDomain K n r)
      (unipMeasure K n r) := by sorry
