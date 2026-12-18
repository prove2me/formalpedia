-- Prove2me | Theorems.hex_64.hex_94.Thm_UpperTheory_TNZ_Grp_P_lamMul_algebraMap_unit_ne_zero
-- name    : UpperTheory.TNZ.Grp.P_lamMul.algebraMap_unit_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T11:01:46.097514+00:00
-- url     : https://prove2.me/theorems/6494393f-3062-5b80-b9f9-8a1a08cf7689
-- title:
--   P lam Mul: algebra Map unit ne zero
-- statement:
--   The P lam Mul construction uses the algebra Map unit ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PLamMul.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PLamMul.lean#L26-L27

import Mathlib
import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_28.hex_83.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PLamMul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ
open UpperTheory.TNZ.Grp
open UpperTheory.TNZ.Grp.P_lamMul
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem UpperTheory.TNZ.Grp.P_lamMul.algebraMap_unit_ne_zero (u : 𝒪[k]ˣ) : algebraMap 𝒪[k] k (u : 𝒪[k]) ≠ 0 := by sorry
